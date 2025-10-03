theory Isabellox_06_Denotations
  imports "HOL-Library.Monad_Syntax" Isabellox_05_Values
begin

section \<open>Denotations\<close>

text \<open>We have everything we need for our denotational semantics now; in principle, we could push 
ahead and start writing the equations. But in practice, the complexity of the types involved makes 
it useful to declare a few more utilities to make handling them more readable.\<close>

subsection \<open>States\<close>

text \<open>Our denotation will not have "states" in the conventional interpreter sense of the word, but
most of the equations will tuple up a return value with an updated memory and output. So it will be
helpful to abstract out this pattern.\<close>

text \<open>In fact, we have two types of state: a successful state, or a failed one. In a failed state, 
whatever the return value, memory, and output used to be are irrelevant, so we don't bother to 
record them; this allows us to identify any two programs that fail with the same error.\<close>

datatype 'a state = 
  SuccessState 'a env "value memory" "output"
  | FailureState failure

primrec combine_state' :: "output \<Rightarrow> 'a state \<Rightarrow> 'a state"  where
  "combine_state' \<omega> (SuccessState \<nu> \<gamma> \<sigma> \<omega>') = SuccessState \<nu> \<gamma> \<sigma> (\<omega> @ \<omega>')"
| "combine_state' \<omega> (FailureState \<omega>') = FailureState (\<omega> \<oplus> \<omega>')"

lemma combine_state'_to_success [simp]: "(SuccessState \<nu> \<gamma> \<sigma> \<omega>' = combine_state' \<omega> \<Sigma>) =
   (\<exists>\<omega>''. \<Sigma> = SuccessState \<nu> \<gamma> \<sigma> \<omega>'' \<and> \<omega>' = \<omega> @ \<omega>'')"
  by (cases \<Sigma>) auto

lemma combine_state'_to_failure [simp]: "(FailureState \<omega>' = combine_state' \<omega> \<Sigma>) =
   (\<exists>\<omega>''. \<Sigma> = FailureState \<omega>'' \<and> \<omega>' = \<omega> \<oplus> \<omega>'')"
  by (cases \<Sigma>) auto

definition combine_state :: "output \<Rightarrow> 'a state set \<Rightarrow> 'a state set" (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> \<Sigma> \<equiv> combine_state' \<omega> ` \<Sigma>"

lemma combine_state_elem [simp]: "(\<Sigma> \<in> \<omega> \<Oplus> \<Sigma>') = (case \<Sigma> of 
      SuccessState \<nu> \<gamma> \<sigma> \<omega>' \<Rightarrow> \<exists>\<omega>''. SuccessState \<nu> \<gamma> \<sigma> \<omega>'' \<in> \<Sigma>' \<and> \<omega>' = \<omega> @ \<omega>''
    | FailureState \<omega>' \<Rightarrow> \<exists>\<omega>''. FailureState \<omega>'' \<in> \<Sigma>' \<and> \<omega>' = \<omega> \<oplus> \<omega>'')"
  by (auto simp add: combine_state_def image_iff split: state.splits)

text \<open>We have to extend our definedness ordering one more time, to cover program states. As with 
memories, we define a generic ordering first and instantiate it on the types we need. If the output
is a failure, we ignore the other components of the state. It's important to note that, regardless 
of the underlying ordering, success and failure states are never related - we will make much use of 
this later, in particular to show that a given denotation never succeeds _and_ fails.\<close>

fun lift_rel_state :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a state \<Rightarrow> 'a state \<Rightarrow> bool" where
  "lift_rel_state ord (SuccessState \<nu> \<gamma> \<sigma> \<omega>) (SuccessState \<nu>' \<gamma>' \<sigma>' \<omega>') = 
    (ord \<nu> \<nu>' \<and> \<gamma> = \<gamma>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<and> \<omega> = \<omega>')"
| "lift_rel_state ord (FailureState \<omega>) (FailureState \<omega>') = (\<omega> = \<omega>')"
| "lift_rel_state ord _ _ = False"

lemma lift_rel_state_Success [simp]: "lift_rel_state ord \<Sigma> (SuccessState \<nu>' \<gamma>' \<sigma>' \<omega>') = 
    (\<exists>\<nu> \<sigma>. \<Sigma> = SuccessState \<nu> \<gamma>' \<sigma> \<omega>' \<and> ord \<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>')"
  by (induction \<Sigma>) auto

lemma lift_rel_state_Success2 [simp]: "lift_rel_state ord (SuccessState \<nu> \<gamma> \<sigma> \<omega>) \<Sigma>' = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma>' = SuccessState \<nu>' \<gamma> \<sigma>' \<omega> \<and> ord \<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>')"
  by (induction \<Sigma>') auto

lemma lift_rel_state_Failure [simp]: "lift_rel_state ord \<Sigma> (FailureState \<omega>') = 
    (\<Sigma> = FailureState \<omega>')"
  by (induction \<Sigma>) simp_all

lemma lift_rel_state_Failure2 [simp]: "lift_rel_state ord (FailureState \<omega>) \<Sigma>' = 
    (\<Sigma>' = FailureState \<omega>)"
  by (induction \<Sigma>') auto

lemma lift_rel_state_refl [simp]: "(\<And>x. R x x) \<Longrightarrow> lift_rel_state R \<Sigma> \<Sigma>"
  by (induction \<Sigma>) simp_all

lemma lift_rel_state_antisym [dest, consumes 2]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> 
    lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>1 \<Longrightarrow> (\<And>x y. R x y \<Longrightarrow> R y x \<Longrightarrow> x = y) \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct) auto

lemma lift_rel_state_trans [elim]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>3 \<Longrightarrow> 
    (\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z) \<Longrightarrow>  lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>3"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct, induction \<Sigma>\<^sub>3) auto

text \<open>We also lift definedness over states with optional values, states with value lists, and so 
on.\<close>

abbreviation lte_value_state :: "value state \<Rightarrow> value state \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Sigma>" 50) where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>' \<equiv> lift_rel_state (\<sqsubseteq>\<^sub>\<nu>) \<Sigma> \<Sigma>'"

lemma lte_value_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
  by simp

lemma lte_value_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_value_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3"
  by auto

lemma lte_value_state_success [simp]: "(SuccessState \<nu> \<gamma> \<sigma> \<omega> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>) = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma> = SuccessState \<nu>' \<gamma> \<sigma>' \<omega> \<and> \<nu> \<sqsubseteq>\<^sub>\<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>')"
  by (induction \<Sigma>) auto

lemma lte_value_state_success2 [simp]: "(\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> SuccessState \<nu> \<gamma> \<sigma> \<omega>) = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma> = SuccessState \<nu>' \<gamma> \<sigma>' \<omega> \<and> \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>)"
  by (induction \<Sigma>) auto

lemma lte_value_state_failure [simp]: "(FailureState err \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>) = (\<Sigma> = FailureState err)"
  by (cases \<Sigma>) auto

lemma lte_value_state_failure2 [simp]: "(\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> FailureState err) = (\<Sigma> = FailureState err)"
  by (cases \<Sigma>) auto

abbreviation lte_values_state :: "value list state \<Rightarrow> value list state \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Sigma>\<^sub>s" 50) 
    where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>' \<equiv> lift_rel_state (list_all2 (\<sqsubseteq>\<^sub>\<nu>)) \<Sigma> \<Sigma>'"

lemma lte_value_list_refl [simp]: "list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs vs"
  by (induction vs) simp_all

lemma lte_value_list_antisym [dest, consumes 2]: "list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs\<^sub>1 vs\<^sub>2 \<Longrightarrow> 
  list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs\<^sub>2 vs\<^sub>1 \<Longrightarrow> vs\<^sub>1 = vs\<^sub>2"
proof (induction vs\<^sub>1 arbitrary: vs\<^sub>2)
  case (Cons a vs\<^sub>1)
  thus ?case by (induction vs\<^sub>2) auto
qed simp_all

lemma lte_value_list_trans [elim]: "list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs\<^sub>1 vs\<^sub>2 \<Longrightarrow> list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs\<^sub>2 vs\<^sub>3 \<Longrightarrow> 
  list_all2 (\<sqsubseteq>\<^sub>\<nu>) vs\<^sub>1 vs\<^sub>3"
proof (induction vs\<^sub>1 arbitrary: vs\<^sub>2 vs\<^sub>3)
  case (Cons v\<^sub>1 vs\<^sub>1) note C = Cons
  thus ?case 
  proof (cases vs\<^sub>2)
    case (Cons v\<^sub>2 vs\<^sub>2)
    with C show ?thesis by (cases vs\<^sub>3) auto
  qed simp_all
qed simp_all

lemma lte_values_state_success [simp]: "(SuccessState \<nu> \<gamma> \<sigma> \<omega> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>) = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma> = SuccessState \<nu>' \<gamma> \<sigma>' \<omega> \<and> list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>')"
  by (induction \<Sigma>) auto

lemma lte_values_state_success2 [simp]: "(\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s SuccessState \<nu> \<gamma> \<sigma> \<omega>) = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma> = SuccessState \<nu>' \<gamma> \<sigma>' \<omega> \<and> list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>' \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>)"
  by (induction \<Sigma>) auto

lemma rel_option_refl [simp]: "(\<And>x. R x x) \<Longrightarrow> rel_option R ov ov"
  by (induction ov) simp_all

lemma rel_option_antisym [dest, consumes 2]: "rel_option R ov\<^sub>1 ov\<^sub>2 \<Longrightarrow> 
    rel_option R ov\<^sub>2 ov\<^sub>1 \<Longrightarrow> (\<And>x y. R x y \<Longrightarrow> R y x \<Longrightarrow> x = y) \<Longrightarrow> ov\<^sub>1 = ov\<^sub>2"
proof (induction ov\<^sub>1)
  case (Some v\<^sub>1)
  thus ?case by (cases ov\<^sub>2) simp_all
qed simp_all

lemma lift_rel_option_trans [elim]: "rel_option R ov\<^sub>1 ov\<^sub>2 \<Longrightarrow> rel_option R ov\<^sub>2 ov\<^sub>3 \<Longrightarrow> 
  (\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z) \<Longrightarrow> rel_option R ov\<^sub>1 ov\<^sub>3"
proof (induction ov\<^sub>1)
  case (Some v\<^sub>1)
  thus ?case 
  proof (induction ov\<^sub>2)
    case (Some v\<^sub>1 v\<^sub>2)
    thus ?case by (cases ov\<^sub>3) simp_all
  qed simp_all
qed simp_all

abbreviation lte_value_option_state :: "value option state \<Rightarrow> value option state \<Rightarrow> bool" 
    (infix "\<sqsubseteq>\<^sub>\<Sigma>\<^sub>o" 50) where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>' \<equiv> lift_rel_state (rel_option (\<sqsubseteq>\<^sub>\<nu>)) \<Sigma> \<Sigma>'"

lemma lte_value_option_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>"
  by simp

lemma lte_value_option_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_value_option_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>o \<Sigma>\<^sub>3"
  using lift_rel_option_trans lte_value_trans lift_rel_state_trans by blast

subsection \<open>Denotation functions\<close>

text \<open>The denotations themselves will be similar to the type of function values from last section: a
function \<open>env \<Rightarrow> value memory \<Rightarrow> 'a state set\<close>, for some output type 'a. Values for expressions, 
updated environments for declarations, and so on.\<close>

type_synonym 'a denotation = "env \<Rightarrow> value memory \<Rightarrow> 'a state set"

text \<open>In our denotational equations, we will often need the set of all values no more defined than 
some particular value - that is, its _downward closure_. We embed this into a full denotation.\<close>

definition pure\<^sub>\<nu> :: "value \<Rightarrow> value denotation" where
  "pure\<^sub>\<nu> \<nu> \<gamma> \<sigma> \<equiv> { SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

definition pure\<^sub>d :: "'a \<Rightarrow> 'a denotation" where
  "pure\<^sub>d a \<gamma> \<sigma> \<equiv> { SuccessState a \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

lemma pure\<^sub>\<nu>_unique [simp]: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<Longrightarrow> \<nu> \<sqsubseteq>\<^sub>\<nu> \<nu>' \<Longrightarrow> pure\<^sub>\<nu> \<nu> \<gamma> \<sigma> \<subseteq> pure\<^sub>\<nu> \<nu>' \<gamma> \<sigma>'"
  by (auto simp add: pure\<^sub>\<nu>_def)

lemma success_in_pure [simp]: "(SuccessState b \<gamma>' \<sigma>' \<omega> \<in> pure\<^sub>d a \<gamma> \<sigma>) = 
    (b = a \<and> \<gamma>' = \<gamma> \<and> \<omega> = empty_output \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>)"
  by (simp add: pure\<^sub>d_def)

lemma failure_in_pure [simp]: "FailureState \<omega> \<notin> pure\<^sub>d a \<gamma> \<sigma>"
  by (simp add: pure\<^sub>d_def)

text \<open>We define a monadic bind operator for denotations: this is the crucial syntactic sugar that 
makes our equations next section readable. The bind operator, in particular, aborts after the first
failed state encountered.\<close>

definition bind\<^sub>d :: "'a denotation \<Rightarrow> ('a \<Rightarrow> 'b denotation) \<Rightarrow> 'b denotation" where
  "bind\<^sub>d d f \<gamma> \<sigma> \<equiv> Set.bind (d \<gamma> \<sigma>) (\<lambda>\<Sigma>'. case \<Sigma>' of 
      SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' 
    | FailureState \<omega> \<Rightarrow> { FailureState \<omega> })"

adhoc_overloading Monad_Syntax.bind bind\<^sub>d

text \<open>We also make a generic failed denotation.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a denotation" where
  "fail \<epsilon> \<gamma> \<sigma> \<equiv> { FailureState (Fail '''' \<epsilon>) }"

lemma fail_unique [simp]: "fail \<epsilon> \<gamma> \<sigma> \<subseteq> fail \<epsilon> \<gamma> \<sigma>'" 
  by (simp add: fail_def)

text \<open>We also define an argument-binding utility. It of course respects our calling conventions, but
it doesn't check that the arities match - we save that for the main semantic definitions.\<close>

primrec bind_args :: "identifier list \<Rightarrow> value list \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> env \<times> value memory"
    where
  "bind_args [] \<nu>s \<rho> \<sigma> = (\<rho>, \<sigma>)"
| "bind_args (x # xs) \<nu>s \<rho> \<sigma> = (
      let (\<alpha>, \<sigma>') = case value_cc (hd \<nu>s) of
          ByValue \<Rightarrow> alloc \<sigma> (hd \<nu>s)
        | ByReference \<alpha>' \<Rightarrow> (\<alpha>', \<sigma>)
      in bind_args xs (tl \<nu>s) (\<rho>(id_name x \<mapsto> \<alpha>)) \<sigma>')"

text \<open>Finally, we lift our state and environment operations into the denotation monad.\<close>

primrec lookup_var_addr :: "identifier \<Rightarrow> env \<Rightarrow> addr denotation" where
  "lookup_var_addr (Name x line) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) x of
      Some \<alpha> \<Rightarrow> pure\<^sub>d \<alpha> \<gamma> \<sigma>
    | None \<Rightarrow> fail (UndefinedVariable x, line) \<gamma> \<sigma>)"

primrec lookup_var :: "identifier \<Rightarrow> env \<Rightarrow> value denotation" where
  "lookup_var (Name x line) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) x of
      Some \<alpha> \<Rightarrow> pure\<^sub>\<nu> (lookup \<sigma> \<alpha>) \<gamma> \<sigma>
    | None \<Rightarrow> fail (UndefinedVariable x, line) \<gamma> \<sigma>)"

definition global_env\<^sub>\<Sigma> :: "env denotation" where
  "global_env\<^sub>\<Sigma> \<gamma> \<sigma> \<equiv> pure\<^sub>d \<gamma> \<gamma> \<sigma>"

definition update_env\<^sub>\<Sigma> :: "string \<Rightarrow> addr \<Rightarrow> unit denotation" where
  "update_env\<^sub>\<Sigma> x \<alpha> \<gamma> \<sigma> \<equiv> pure\<^sub>d () (\<gamma>(x \<mapsto> \<alpha>)) \<sigma>"

definition lookup_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value denotation" where
  "lookup_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> pure\<^sub>\<nu> (lookup \<sigma> \<alpha>) \<gamma> \<sigma>"

definition allocate_mem\<^sub>\<Sigma> :: "(addr \<Rightarrow> value) \<Rightarrow> addr denotation" where
  "allocate_mem\<^sub>\<Sigma> \<nu> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>, \<sigma>') = alloc \<sigma> (\<nu> (next_addr \<sigma>))
    in pure\<^sub>d \<alpha> \<gamma> \<sigma>'"

definition allocate_ptr_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> addr denotation" where
  "allocate_ptr_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>', \<sigma>') = alloc_ptr \<sigma> \<alpha>
    in pure\<^sub>d \<alpha>' \<gamma> \<sigma>'"

definition output\<^sub>\<Sigma> :: "string \<Rightarrow> unit denotation" where
  "output\<^sub>\<Sigma> s \<gamma> \<sigma> \<equiv> { SuccessState () \<gamma> \<sigma> s }"

definition update_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value \<Rightarrow> unit denotation" where
  "update_mem\<^sub>\<Sigma> \<alpha> \<nu> \<gamma> \<sigma> \<equiv> pure\<^sub>d () \<gamma> (update \<sigma> \<alpha> \<nu>)"

primrec state_output :: "'a state \<Rightarrow> output + failure" where
  "state_output (SuccessState \<nu> \<gamma> \<sigma> \<omega>) = Inl \<omega>"
| "state_output (FailureState \<omega>) = Inr \<omega>"

text \<open>And now we can define function application, which will be useful in the full semantics. It's 
a bit messy, thanks to the complexity of the function domain, but the basic idea is: collect all the 
states matching the output of the function when applied to all the states matching the input of the 
function, where "matching" means at least as defined on the input and at _most_ as defined on the 
output. In this way, we can ensure that we don't "create information", but also aren't unduly 
restricted by an underdefined value. (This is covered in more detail in Siek's paper.)\<close>

fun output_to_state :: "((value \<times> value memory \<times> output) + failure) \<Rightarrow> value denotation" where
  "output_to_state (Inl (\<nu>, \<sigma>, \<omega>)) \<gamma> \<sigma>' = \<omega> \<Oplus> pure\<^sub>\<nu> \<nu> \<gamma> \<sigma>"
| "output_to_state (Inr (Fail \<omega> \<epsilon>)) \<gamma> \<sigma>' = \<omega> \<Oplus> fail \<epsilon> \<gamma> \<sigma>'"

primrec "apply" :: "function \<Rightarrow> value list \<Rightarrow> value denotation" where
  "apply (VFFunc x a f) \<nu>s \<gamma> \<sigma> = 
    Set.bind { out. \<exists>\<sigma>\<^sub>1 \<nu>s\<^sub>1. \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), out) \<in> fset f } 
      (\<lambda>ff. output_to_state ff \<gamma> \<sigma>)"

text \<open>There are also two closure properties of denotation sets we need. First, we need to know if a 
denotation is _downwardly closed_ - if, for every value in the set, all less-defined values are also 
in the set - and _closed under joins_: if, for any two values in the set, there is a third value 
more defined than either of them, and it is also in the set. Since non-function values are "flat" - 
that is, have no nontrivial definedness relation - then the denotation of, say, a numeric expression 
that is closed in both directions can evaluate to no more than one number. (Nontermination means it 
could still evaluate to _no_ numbers.) For functions, the closure properties show that the semantics 
do actually approximate a single function, rather than spinning off in all directions.\<close>

definition downwardly_closed :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a denotation \<Rightarrow> bool" where
  "downwardly_closed ord d \<equiv> (\<forall>\<gamma> \<sigma> \<Sigma> \<Sigma>'. \<Sigma> \<in> d \<gamma> \<sigma> \<longrightarrow> lift_rel_state ord \<Sigma>' \<Sigma> \<longrightarrow> \<Sigma>' \<in> d \<gamma> \<sigma>)"

definition closed_under_joins :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a denotation \<Rightarrow> bool" where
  "closed_under_joins ord d \<equiv> 
    (\<forall>\<gamma> \<sigma> \<Sigma>\<^sub>1 \<Sigma>\<^sub>2. \<Sigma>\<^sub>1 \<in> d \<gamma> \<sigma> \<longrightarrow> \<Sigma>\<^sub>2 \<in> d \<gamma> \<sigma> \<longrightarrow> 
      (\<exists>\<Sigma>\<^sub>3 \<in> d \<gamma> \<sigma>. lift_rel_state ord \<Sigma>\<^sub>1 \<Sigma>\<^sub>3 \<and> lift_rel_state ord \<Sigma>\<^sub>2 \<Sigma>\<^sub>3))"

lemma failure_closed_under_joins [dest]: "FailureState \<omega> \<in> d \<gamma> \<sigma> \<Longrightarrow> closed_under_joins ord d \<Longrightarrow> 
    d \<gamma> \<sigma> = {FailureState \<omega>}"
  by (simp add: closed_under_joins_def) fastforce

text \<open>To prove our closure properties, we need a couple of subsidiary properties: a value is 
_singular_ if it is unrelated to any other value (so a flat domain is one where every value is 
singular), and a denotation is _monotonic_ if less-defined inputs produce smaller outputs.\<close>

definition singular :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "singular ord a \<equiv> ((\<forall>b. ord a b \<longrightarrow> b = a) \<and> (\<forall>b. ord b a \<longrightarrow> b = a))"

definition monotonic :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'b denotation) \<Rightarrow> bool" where
  "monotonic ord f \<equiv> (\<forall>\<gamma> \<sigma> \<sigma>' a a'. ord a a' \<longrightarrow> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<longrightarrow> f a \<gamma> \<sigma> \<subseteq> f a' \<gamma> \<sigma>')"

text \<open>All of our denotational utility functions have been carefully designed to inherit these 
closure properties.\<close>

lemma downwardly_closed_pure\<^sub>\<nu> [simp]: "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (pure\<^sub>\<nu> \<nu>)" 
  by (auto simp add: downwardly_closed_def pure\<^sub>\<nu>_def) auto

lemma closed_under_joins_pure\<^sub>\<nu> [simp]: "closed_under_joins (\<sqsubseteq>\<^sub>\<nu>) (pure\<^sub>\<nu> \<nu>)"
proof (unfold closed_under_joins_def pure\<^sub>\<nu>_def, rule, rule, rule, rule, rule, rule)
  fix \<gamma> \<sigma> \<Sigma>\<^sub>1 \<Sigma>\<^sub>2
  assume "\<Sigma>\<^sub>1 \<in> {SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}"
    and "\<Sigma>\<^sub>2 \<in> {SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}"
  hence "SuccessState \<nu> \<gamma> \<sigma> empty_output \<in> 
    {SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>} \<and>  
    \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> SuccessState \<nu> \<gamma> \<sigma> empty_output \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> SuccessState \<nu> \<gamma> \<sigma> empty_output" by auto
  thus "\<exists>\<Sigma>'' \<in> {SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}. 
    \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>'' \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>''" by blast
qed

lemma monotonic_pure\<^sub>\<nu> [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) pure\<^sub>\<nu>"
  by (auto simp add: monotonic_def pure\<^sub>\<nu>_def)

lemma monotonic_pure\<^sub>\<nu>k [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) (\<lambda>_. pure\<^sub>\<nu> \<nu>)"
  by (auto simp add: monotonic_def pure\<^sub>\<nu>_def)

lemma monotonic_pure\<^sub>\<nu>_lookup [simp]: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<Longrightarrow> pure\<^sub>\<nu> (lookup \<sigma> x) \<gamma> \<sigma> \<subseteq> pure\<^sub>\<nu> (lookup \<sigma>' x) \<gamma> \<sigma>'"
  by (simp add: pure\<^sub>\<nu>_def) fastforce

lemma downwardly_closed_pure\<^sub>d [simp]: "singular ord k \<Longrightarrow> downwardly_closed ord (pure\<^sub>d k)"
  by (auto simp add: downwardly_closed_def pure\<^sub>d_def singular_def) fastforce

lemma closed_under_joins_pure\<^sub>d [simp]: "ord k k \<Longrightarrow> closed_under_joins ord (pure\<^sub>d k)"
proof (unfold closed_under_joins_def pure\<^sub>d_def, rule, rule, rule, rule, rule, rule)
  fix \<gamma> \<sigma> \<Sigma>\<^sub>1 \<Sigma>\<^sub>2
  assume "ord k k" and "\<Sigma>\<^sub>1 \<in> {SuccessState k \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}"
    and "\<Sigma>\<^sub>2 \<in> {SuccessState k \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}"
  hence "SuccessState k \<gamma> \<sigma> empty_output \<in> {SuccessState k \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>} \<and>  
    lift_rel_state ord \<Sigma>\<^sub>1 (SuccessState k \<gamma> \<sigma> empty_output) \<and>   
    lift_rel_state ord \<Sigma>\<^sub>2 (SuccessState k \<gamma> \<sigma> empty_output)" by auto
  thus "\<exists>\<Sigma>'' \<in> {SuccessState k \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>}. 
    lift_rel_state ord \<Sigma>\<^sub>1 \<Sigma>'' \<and> lift_rel_state ord \<Sigma>\<^sub>2 \<Sigma>''" by blast
qed

lemma monotonic_pure\<^sub>d [simp]: "monotonic ord (\<lambda>_. pure\<^sub>d k)"
  by (auto simp add: monotonic_def pure\<^sub>d_def)

lemma downwardly_closed_list_all_nil [simp]: "downwardly_closed (list_all2 ord) (pure\<^sub>d [])"
  by (auto simp add: downwardly_closed_def pure\<^sub>d_def) auto

lemma downwardly_closed_bind [simp]: "(\<And>\<nu>. downwardly_closed ord (f \<nu>)) \<Longrightarrow> 
  downwardly_closed ord (d \<bind> f)"
proof -
  assume F: "\<And>\<nu>. downwardly_closed ord (f \<nu>)"
  have "\<And>\<gamma> \<sigma> \<Sigma> \<Sigma>'. \<Sigma> \<in> (d \<bind> f) \<gamma> \<sigma> \<Longrightarrow> lift_rel_state ord \<Sigma>' \<Sigma> \<Longrightarrow> \<Sigma>' \<in> (d \<bind> f) \<gamma> \<sigma>" 
  proof -
    fix \<gamma> \<sigma> \<Sigma> \<Sigma>'
    assume R: "lift_rel_state ord \<Sigma>' \<Sigma>"
    assume "\<Sigma> \<in> (d \<bind> f) \<gamma> \<sigma>"
    then obtain \<Sigma>\<^sub>1 where S1: "\<Sigma>\<^sub>1 \<in> d \<gamma> \<sigma> \<and> \<Sigma> \<in> (case \<Sigma>\<^sub>1 of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
      | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" by (auto simp add: bind\<^sub>d_def)
    with F R have "\<Sigma>' \<in> (case \<Sigma>\<^sub>1 of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
      | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
        by (auto simp add: downwardly_closed_def split: state.splits)
    with S1 show "\<Sigma>' \<in> (d \<bind> f) \<gamma> \<sigma>" by (auto simp add: bind\<^sub>d_def)
  qed
  thus ?thesis by (simp add: downwardly_closed_def)
qed

lemma closed_under_joins_bind [simp]: "closed_under_joins ord' d \<Longrightarrow> 
  (\<And>\<nu>. closed_under_joins ord (f \<nu>)) \<Longrightarrow> monotonic ord' f \<Longrightarrow> closed_under_joins ord (d \<bind> f)"
proof -
  assume CJD: "closed_under_joins ord' d"
  assume CJF: "\<And>\<nu>. closed_under_joins ord (f \<nu>)"
  assume MF: "monotonic ord' f"
  have "\<And>\<gamma> \<sigma> \<Sigma>\<^sub>1 \<Sigma>\<^sub>2. \<Sigma>\<^sub>1 \<in> (d \<bind> f) \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> (d \<bind> f) \<gamma> \<sigma> \<Longrightarrow>
    \<exists>\<Sigma>\<^sub>3 \<in> (d \<bind> f) \<gamma> \<sigma>. lift_rel_state ord \<Sigma>\<^sub>1 \<Sigma>\<^sub>3 \<and> lift_rel_state ord \<Sigma>\<^sub>2 \<Sigma>\<^sub>3" 
  proof -
    fix \<gamma> \<sigma> \<Sigma>\<^sub>1 \<Sigma>\<^sub>2
    assume "\<Sigma>\<^sub>1 \<in> (d \<bind> f) \<gamma> \<sigma>"
    then obtain \<Sigma>\<^sub>1' where S1: "\<Sigma>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> \<Sigma>\<^sub>1 \<in> (case \<Sigma>\<^sub>1' of 
      SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
        by (auto simp add: bind\<^sub>d_def)
    assume "\<Sigma>\<^sub>2 \<in> (d \<bind> f) \<gamma> \<sigma>"
    then obtain \<Sigma>\<^sub>2' where S2: "\<Sigma>\<^sub>2' \<in> d \<gamma> \<sigma> \<and> \<Sigma>\<^sub>2 \<in> (case \<Sigma>\<^sub>2' of 
      SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
        by (auto simp add: bind\<^sub>d_def)
    thus "\<exists>\<Sigma>\<^sub>3 \<in> (d \<bind> f) \<gamma> \<sigma>. lift_rel_state ord \<Sigma>\<^sub>1 \<Sigma>\<^sub>3 \<and> lift_rel_state ord \<Sigma>\<^sub>2 \<Sigma>\<^sub>3"  
    proof (cases \<Sigma>\<^sub>1)
      case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1) note SS1 = SuccessState
      with S1 obtain \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1' \<omega>\<^sub>1'' where S1': "\<Sigma>\<^sub>1' = SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1' \<and>
        SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<and> \<omega>\<^sub>1 = \<omega>\<^sub>1' @ \<omega>\<^sub>1''" by (auto split: state.splits)
      from CJD S1 S2 have "\<exists>\<Sigma>\<^sub>3' \<in> d \<gamma> \<sigma>. lift_rel_state ord' \<Sigma>\<^sub>1' \<Sigma>\<^sub>3' \<and> lift_rel_state ord' \<Sigma>\<^sub>2' \<Sigma>\<^sub>3'"
        by (simp add: closed_under_joins_def)
      with S1' obtain \<nu>\<^sub>3' \<sigma>\<^sub>3' \<nu>\<^sub>2' \<sigma>\<^sub>2' where S2': "SuccessState \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<omega>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> 
        ord' \<nu>\<^sub>1' \<nu>\<^sub>3' \<and> \<sigma>\<^sub>1' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3' \<and> \<Sigma>\<^sub>2' = SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>1' \<sigma>\<^sub>2' \<omega>\<^sub>1' \<and> ord' \<nu>\<^sub>2' \<nu>\<^sub>3' \<and> \<sigma>\<^sub>2' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3'" 
          by auto
      thus ?thesis 
      proof (cases \<Sigma>\<^sub>2)
        case (SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2)
        with S2 S2' obtain \<omega>\<^sub>2'' where W2: "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>2' \<gamma>\<^sub>1' \<sigma>\<^sub>2' \<and> 
          \<omega>\<^sub>2 = \<omega>\<^sub>1' @ \<omega>\<^sub>2''" by auto
        with MF S2' have F1: "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3'" 
          by (simp add: monotonic_def) blast
        from MF S1' S2' have "SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3'" 
          by (simp add: monotonic_def) blast
        with CJF F1 have "\<exists>\<Sigma>\<^sub>3 \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3'. lift_rel_state ord (SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2'') \<Sigma>\<^sub>3 \<and> 
          lift_rel_state ord (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1'') \<Sigma>\<^sub>3" 
            by (simp add: closed_under_joins_def del: lift_rel_state_Success2)
        then obtain \<nu>\<^sub>3 \<sigma>\<^sub>3 where "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>2 \<sigma>\<^sub>3 \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<and> ord \<nu>\<^sub>2 \<nu>\<^sub>3 \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<and> 
          ord \<nu>\<^sub>1 \<nu>\<^sub>3 \<and> \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<and> \<omega>\<^sub>1'' = \<omega>\<^sub>2'' \<and> \<gamma>\<^sub>1 = \<gamma>\<^sub>2" by auto
        with S1' W2 S2' have "\<exists>\<Sigma>\<^sub>3'. \<Sigma>\<^sub>3' \<in> d \<gamma> \<sigma> \<and> SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<omega>\<^sub>1 \<in> (case \<Sigma>\<^sub>3' of 
            SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
          | FailureState \<omega> \<Rightarrow> {FailureState \<omega>}) \<and> ord \<nu>\<^sub>1 \<nu>\<^sub>3 \<and> \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<and> ord \<nu>\<^sub>2 \<nu>\<^sub>3 \<and> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<and> 
            \<omega>\<^sub>1 = \<omega>\<^sub>2 \<and> \<gamma>\<^sub>1 = \<gamma>\<^sub>2" by auto
        hence "SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<omega>\<^sub>1 \<in> (d \<bind> f) \<gamma> \<sigma> \<and> 
          lift_rel_state ord (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1) (SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<omega>\<^sub>1) \<and> 
          lift_rel_state ord (SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2) (SuccessState \<nu>\<^sub>3 \<gamma>\<^sub>1 \<sigma>\<^sub>3 \<omega>\<^sub>1)" 
            by (auto simp add: bind\<^sub>d_def)
        with SS1 SuccessState show ?thesis by blast
      next
        case (FailureState \<omega>\<^sub>2)
        with S2 S2' S1' obtain \<omega>\<^sub>2'' where "FailureState \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>2' \<gamma>\<^sub>1' \<sigma>\<^sub>2' \<and> 
          SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1'" by auto
        with MF S2' have "FailureState \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<and> 
          SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3'" by (simp add: monotonic_def) blast
        with CJF MF have False by auto
        thus ?thesis by simp
      qed
    next
      case (FailureState \<omega>\<^sub>1) note FS1 = FailureState
      thus ?thesis
      proof (cases \<Sigma>\<^sub>1')
        case (SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1') note SS1 = SuccessState
        with CJD S1 S2 FS1 show ?thesis
        proof (cases \<Sigma>\<^sub>2')
          case (SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2') note SS2 = SuccessState
          thus ?thesis
          proof (cases \<Sigma>\<^sub>2)
            case (SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2)
            from S1 FS1 SS1 obtain \<omega>\<^sub>1'' where W1: "SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> 
              FailureState \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<and> \<omega>\<^sub>1 = \<omega>\<^sub>1' \<oplus> \<omega>\<^sub>1''" by auto
            from S2 SS2 SuccessState obtain \<omega>\<^sub>2'' where W2: "SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2' \<in> d \<gamma> \<sigma> \<and> 
              SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<and> \<omega>\<^sub>2 = \<omega>\<^sub>2' @ \<omega>\<^sub>2''" by auto
            with CJD W1 obtain \<Sigma>\<^sub>3' where "\<Sigma>\<^sub>3' \<in> d \<gamma> \<sigma> \<and> 
              lift_rel_state ord' (SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1') \<Sigma>\<^sub>3' \<and> 
              lift_rel_state ord' (SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2') \<Sigma>\<^sub>3'" 
                by (metis closed_under_joins_def)
            then obtain \<nu>\<^sub>3' \<sigma>\<^sub>3' where S3: "SuccessState \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<omega>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> ord' \<nu>\<^sub>1' \<nu>\<^sub>3' \<and> 
              \<sigma>\<^sub>1' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3' \<and> \<gamma>\<^sub>2' = \<gamma>\<^sub>1' \<and> \<omega>\<^sub>2' = \<omega>\<^sub>1' \<and> ord' \<nu>\<^sub>2' \<nu>\<^sub>3' \<and> \<sigma>\<^sub>2' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3'" by auto
            with W1 W2 MF have "FailureState \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<and> 
              SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>2' \<sigma>\<^sub>3'" by (simp add: monotonic_def) blast
            with CJF S3 show ?thesis by auto
          next
            case (FailureState \<omega>\<^sub>2)
            from S1 FS1 SS1 obtain \<omega>\<^sub>1'' where W1: "SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> 
              FailureState \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<and> \<omega>\<^sub>1 = \<omega>\<^sub>1' \<oplus> \<omega>\<^sub>1''" by auto
            from S2 SS2 FailureState obtain \<omega>\<^sub>2'' where W2: "SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2' \<in> d \<gamma> \<sigma> \<and> 
              FailureState \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<and> \<omega>\<^sub>2 = \<omega>\<^sub>2' \<oplus> \<omega>\<^sub>2''" by auto
            with CJD W1 obtain \<Sigma>\<^sub>3' where "\<Sigma>\<^sub>3' \<in> d \<gamma> \<sigma> \<and> 
              lift_rel_state ord' (SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1' \<sigma>\<^sub>1' \<omega>\<^sub>1') \<Sigma>\<^sub>3' \<and> 
              lift_rel_state ord' (SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>2' \<sigma>\<^sub>2' \<omega>\<^sub>2') \<Sigma>\<^sub>3'" 
                by (metis closed_under_joins_def)
            then obtain \<nu>\<^sub>3' \<sigma>\<^sub>3' where S3: "SuccessState \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<omega>\<^sub>1' \<in> d \<gamma> \<sigma> \<and> ord' \<nu>\<^sub>1' \<nu>\<^sub>3' \<and> 
              \<sigma>\<^sub>1' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3' \<and> \<gamma>\<^sub>2' = \<gamma>\<^sub>1' \<and> \<omega>\<^sub>2' = \<omega>\<^sub>1' \<and> ord' \<nu>\<^sub>2' \<nu>\<^sub>3' \<and> \<sigma>\<^sub>2' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3'" by auto
            with MF W1 W2 have "FailureState \<omega>\<^sub>1'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3' \<and> 
              FailureState \<omega>\<^sub>2'' \<in> f \<nu>\<^sub>3' \<gamma>\<^sub>1' \<sigma>\<^sub>3'" by (simp add: monotonic_def) blast
            with CJF W1 W2 S3 have "\<exists>\<Sigma>\<^sub>3. \<Sigma>\<^sub>3 \<in> d \<gamma> \<sigma> \<and> FailureState \<omega>\<^sub>1 \<in> (case \<Sigma>\<^sub>3 of 
                SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' 
              | FailureState \<omega> \<Rightarrow> {FailureState \<omega>}) \<and> \<omega>\<^sub>2 = \<omega>\<^sub>1" by fastforce
            hence "(FailureState \<omega>\<^sub>1) \<in> (d \<bind> f) \<gamma> \<sigma> \<and> 
              lift_rel_state ord (FailureState \<omega>\<^sub>1) (FailureState \<omega>\<^sub>1) \<and> 
              lift_rel_state ord (FailureState \<omega>\<^sub>2) (FailureState \<omega>\<^sub>1)" 
                by (auto simp add: bind\<^sub>d_def)
            with FS1 FailureState show ?thesis by blast
          qed
        qed auto
      next
        case (FailureState \<omega>\<^sub>1')
        with CJD S1 FS1 S2 have FS2: "\<Sigma>\<^sub>2' = FailureState \<omega>\<^sub>1 \<and> \<Sigma>\<^sub>2 = FailureState \<omega>\<^sub>1" 
          by fastforce
        with CJD S1 FS1 FailureState have "(FailureState \<omega>\<^sub>1) \<in> (d \<bind> f) \<gamma> \<sigma> \<and> 
          lift_rel_state ord (FailureState \<omega>\<^sub>1) (FailureState \<omega>\<^sub>1) \<and> 
          lift_rel_state ord (FailureState \<omega>\<^sub>1) (FailureState \<omega>\<^sub>1)" 
            by (auto simp add: bind\<^sub>d_def)
        with FS1 FS2 show ?thesis by blast
      qed
    qed
  qed
  thus ?thesis by (simp add: closed_under_joins_def)
qed

lemma monotonic_bind1 [simp]: "monotonic ord a \<Longrightarrow> monotonic ord (\<lambda>v. bind\<^sub>d (a v) f)"
proof (unfold monotonic_def bind\<^sub>d_def, rule, rule, rule, rule, rule, rule, rule, rule)
  fix \<gamma> \<sigma> \<sigma>' v v' x
  assume A: "\<forall>\<gamma> \<sigma> \<sigma>' aa a'. ord aa a' \<longrightarrow> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<longrightarrow> a aa \<gamma> \<sigma> \<subseteq> a a' \<gamma> \<sigma>'"
  assume V: "ord v v'"
  assume S: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>'"
  assume "x \<in> a v \<gamma> \<sigma> \<bind> (\<lambda>\<Sigma>'. case \<Sigma>' of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' 
    | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})"
  then obtain b where B: "b \<in> a v \<gamma> \<sigma> \<and> x \<in> (case b of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
    | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" by auto
  with A V S show "x \<in> a v' \<gamma> \<sigma>' \<bind> (\<lambda>\<Sigma>'. case \<Sigma>' of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
    | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
  proof (cases b)
    case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1) 
    with A V S B show ?thesis 
    proof (cases x)
      case (FailureState \<omega>\<^sub>2)
      moreover with B SuccessState obtain \<omega>\<^sub>3 where "SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<in> a v \<gamma> \<sigma> \<and> 
        FailureState \<omega>\<^sub>3 \<in> f \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<and> \<omega>\<^sub>2 = \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>3" by auto
      moreover with A V S have "\<exists>xx. xx \<in> a v' \<gamma> \<sigma>' \<and> FailureState (\<omega>\<^sub>1 \<oplus> \<omega>\<^sub>3) \<in> (case xx of 
        SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" by force
      ultimately show ?thesis by auto
    qed force+
  qed force+
qed

lemma downwardly_closed_cons [simp]: "downwardly_closed ord a \<Longrightarrow> 
  downwardly_closed (list_all2 ord) as \<Longrightarrow> 
    downwardly_closed (list_all2 ord) (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as'))))"
proof -
  assume DCA: "downwardly_closed ord a"
  assume DCAS: "downwardly_closed (list_all2 ord) as"
  have "\<And>\<gamma> \<sigma> \<Sigma> \<Sigma>'. \<Sigma> \<in> (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as')))) \<gamma> \<sigma> \<Longrightarrow> 
    lift_rel_state (list_all2 ord) \<Sigma>' \<Sigma> \<Longrightarrow> 
    \<Sigma>' \<in> (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as')))) \<gamma> \<sigma>"
  proof -
    fix \<gamma> \<sigma> \<Sigma> \<Sigma>'
    assume R: "lift_rel_state (list_all2 ord) \<Sigma>' \<Sigma>"
    assume "\<Sigma> \<in> (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as')))) \<gamma> \<sigma>"
    then obtain \<Sigma>\<^sub>1 where S1: "\<Sigma>\<^sub>1 \<in> a \<gamma> \<sigma> \<and> \<Sigma> \<in> (case \<Sigma>\<^sub>1 of 
        SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> (as \<bind> (\<lambda>as'. pure\<^sub>d (\<nu> # as'))) \<gamma>' \<sigma>'
      | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" by (auto simp add: bind\<^sub>d_def)
    with R show "\<Sigma>' \<in> (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as')))) \<gamma> \<sigma>" 
    proof (cases \<Sigma>\<^sub>1)
      case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1) note SS1 = SuccessState
      thus ?thesis 
      proof (cases \<Sigma>)
        case (SuccessState \<nu>\<^sub>0 \<gamma>\<^sub>0 \<sigma>\<^sub>0 \<omega>\<^sub>0)
        with S1 SS1 obtain \<omega>\<^sub>2 \<Sigma>\<^sub>2 where S2: "\<Sigma>\<^sub>2 \<in> as \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<and> SuccessState \<nu>\<^sub>0 \<gamma>\<^sub>0 \<sigma>\<^sub>0 \<omega>\<^sub>2 \<in> (case \<Sigma>\<^sub>2 of 
            SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> pure\<^sub>d (\<nu>\<^sub>1 # \<nu>) \<gamma>' \<sigma>'
          | FailureState \<omega> \<Rightarrow> {FailureState \<omega>}) \<and> \<omega>\<^sub>0 = \<omega>\<^sub>1 @ \<omega>\<^sub>2" by (auto simp add: bind\<^sub>d_def)
        then obtain \<nu>\<^sub>2 \<sigma>\<^sub>2 where SS2: "\<Sigma>\<^sub>2 = SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>0 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<and> \<nu>\<^sub>0 = \<nu>\<^sub>1 # \<nu>\<^sub>2 \<and> \<sigma>\<^sub>0 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2" 
          by (simp split: state.splits) fastforce+
        with R SuccessState obtain \<nu>' \<sigma>' where S': "\<Sigma>' = SuccessState \<nu>' \<gamma>\<^sub>0 \<sigma>' \<omega>\<^sub>0 \<and> 
          list_all2 ord \<nu>' (\<nu>\<^sub>1 # \<nu>\<^sub>2) \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>0" by auto
        then obtain \<nu>\<^sub>1' \<nu>\<^sub>2' where V: "\<nu>' = \<nu>\<^sub>1' # \<nu>\<^sub>2' \<and> ord \<nu>\<^sub>1' \<nu>\<^sub>1 \<and> list_all2 ord \<nu>\<^sub>2' \<nu>\<^sub>2" 
          by (cases \<nu>') auto
        define \<Sigma>\<^sub>1' where "\<Sigma>\<^sub>1' \<equiv> SuccessState \<nu>\<^sub>1' \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1"
        from DCAS S2 SS2 V have "SuccessState \<nu>\<^sub>2' \<gamma>\<^sub>0 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> as \<gamma>\<^sub>1 \<sigma>\<^sub>1" 
          by (auto simp add: downwardly_closed_def)
        with DCA S1 SS1 S2 SS2 S' V have "\<Sigma>\<^sub>1' \<in> a \<gamma> \<sigma> \<and> \<Sigma>' \<in> (case \<Sigma>\<^sub>1' of 
            SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> (as \<bind> (\<lambda>as'. pure\<^sub>d (\<nu> # as'))) \<gamma>' \<sigma>'
          | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
            by (auto simp add: \<Sigma>\<^sub>1'_def bind\<^sub>d_def downwardly_closed_def split: state.splits)
        thus ?thesis by (auto simp add: bind\<^sub>d_def)
      next
        case (FailureState \<omega>\<^sub>0)
        with S1 SS1 obtain \<omega>\<^sub>2 \<Sigma>\<^sub>2 where "\<Sigma>\<^sub>2 \<in> as \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<and> \<omega>\<^sub>0 = \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2 \<and>
          FailureState \<omega>\<^sub>2 \<in> (case \<Sigma>\<^sub>2 of 
              SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> pure\<^sub>d (\<nu>\<^sub>1 # \<nu>) \<gamma>' \<sigma>'
            | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" by (auto simp add: bind\<^sub>d_def)
        with S1 SS1 have "\<Sigma>\<^sub>1 \<in> a \<gamma> \<sigma> \<and> FailureState \<omega>\<^sub>0 \<in> (case \<Sigma>\<^sub>1 of 
            SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> (as \<bind> (\<lambda>as'. pure\<^sub>d (\<nu> # as'))) \<gamma>' \<sigma>'
          | FailureState \<omega> \<Rightarrow> {FailureState \<omega>})" 
            by (auto simp add: bind\<^sub>d_def split: state.splits)
        with R FailureState show ?thesis by (auto simp add: bind\<^sub>d_def)
      qed
    qed (auto simp add: bind\<^sub>d_def split: state.splits)
  qed
  thus "downwardly_closed (list_all2 ord) (a \<bind> (\<lambda>a'. as \<bind> (\<lambda>as'. pure\<^sub>d (a' # as'))))"
    by (simp add: downwardly_closed_def)
qed

lemma monotonic_bind [simp]: "monotonic ord d \<Longrightarrow> (\<And>b. monotonic ord (\<lambda>a. f a b)) \<Longrightarrow> 
  monotonic ord (\<lambda>a. d a \<bind> f a)"
proof (unfold monotonic_def bind\<^sub>d_def, rule, rule, rule, rule, rule, rule, rule, rule)
  fix \<gamma> \<sigma> \<sigma>' a a' b
  assume OA: "ord a a'"
  assume OS: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>'"
  assume MD: "\<forall>\<gamma> \<sigma> \<sigma>' a a'. ord a a' \<longrightarrow> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<longrightarrow> d a \<gamma> \<sigma> \<subseteq> d a' \<gamma> \<sigma>'"
  assume "b \<in> d a \<gamma> \<sigma> \<bind> (\<lambda>c. case c of SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> \<omega>\<^sub>1 \<Oplus> f a \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1
    | FailureState \<omega>\<^sub>1 \<Rightarrow> {FailureState \<omega>\<^sub>1})"
  then obtain c where C: "c \<in> d a \<gamma> \<sigma> \<and> b \<in> (case c of SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> \<omega>\<^sub>1 \<Oplus> f a \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1
    | FailureState \<omega>\<^sub>1 \<Rightarrow> {FailureState \<omega>\<^sub>1})" by auto
  assume "\<And>b. \<forall>\<gamma> \<sigma> \<sigma>' a a'. ord a a' \<longrightarrow> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<longrightarrow> f a b \<gamma> \<sigma> \<subseteq> f a' b \<gamma> \<sigma>'"
  with OA have "\<And>\<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1. f a \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<subseteq> f a' \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1" by simp
  with C have "b \<in> (case c of SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> \<omega>\<^sub>1 \<Oplus> f a' \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1
    | FailureState \<omega>\<^sub>1 \<Rightarrow> {FailureState \<omega>\<^sub>1})" by (auto split: state.splits) blast+
  moreover from OA OS MD C have "c \<in> d a' \<gamma> \<sigma>'" by blast
  ultimately show "b \<in> d a' \<gamma> \<sigma>' \<bind> (\<lambda>c'. case c' of SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> \<omega>\<^sub>1 \<Oplus> f a' \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1
    | FailureState \<omega>\<^sub>1 \<Rightarrow> {FailureState \<omega>\<^sub>1})" by auto
qed

lemma downwardly_closed_fail [simp]: "downwardly_closed ord (fail \<epsilon>)" 
  by (simp add: downwardly_closed_def fail_def)

lemma closed_under_joins_fail [simp]: "closed_under_joins ord (fail \<epsilon>)" 
  by (simp add: closed_under_joins_def fail_def)

lemma downwardly_closed_lookup_var [simp]: "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (lookup_var x \<rho>)"
proof (cases x)
  case (Name x line)
  moreover have "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (fail (UndefinedVariable x, line))" by simp
  moreover have "\<And>\<sigma> \<alpha>. downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (pure\<^sub>\<nu> (lookup \<sigma> \<alpha>))" by simp
  ultimately show ?thesis by (auto simp add: downwardly_closed_def split: option.splits)
qed

lemma closed_under_joins_lookup_var [simp]: "closed_under_joins (\<sqsubseteq>\<^sub>\<nu>) (lookup_var x \<rho>)"
proof (cases x)
  case (Name x line)
  moreover have "closed_under_joins (\<sqsubseteq>\<^sub>\<nu>) (fail (UndefinedVariable x, line))" by simp
  moreover have "\<And>\<sigma> \<alpha>. closed_under_joins (\<sqsubseteq>\<^sub>\<nu>) (pure\<^sub>\<nu> (lookup \<sigma> \<alpha>))" by simp
  ultimately show ?thesis by (auto simp add: closed_under_joins_def split: option.splits)
qed

lemma monotonic_lookup_var [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) (\<lambda>_. lookup_var x \<rho>)"
  by (cases x) (simp_all add: monotonic_def map_add_def split: option.splits)

lemma monotonic_lookup_var_addr [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) (\<lambda>_. lookup_var_addr x \<rho>)"
  by (cases x) (auto simp add: monotonic_def pure\<^sub>d_def split: option.splits)

lemma downwardly_closed_lookup_mem [simp]: "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (lookup_mem\<^sub>\<Sigma> \<alpha>)" 
proof -
  have "\<And>\<sigma>. downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (pure\<^sub>\<nu> (lookup \<sigma> \<alpha>))" by simp
  thus ?thesis by (simp add: downwardly_closed_def lookup_mem\<^sub>\<Sigma>_def)
qed

lemma monotonic_update_mem\<^sub>\<Sigma> [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) (\<lambda>_. update_mem\<^sub>\<Sigma> \<alpha> \<nu>)"
  by (auto simp add: monotonic_def update_mem\<^sub>\<Sigma>_def pure\<^sub>d_def) auto

lemma monotonic_list_all [simp]: "monotonic (\<sqsubseteq>\<^sub>\<nu>) (\<lambda>_. f) \<Longrightarrow> monotonic (list_all2 (\<sqsubseteq>\<^sub>\<nu>)) (\<lambda>_. f)"
  by (auto simp add: monotonic_def) (metis lte_value_refl)

lemma downwardly_closed_output_to_state [simp]: "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (output_to_state out)"
proof -
  have "\<And>\<gamma> \<sigma> \<Sigma> \<Sigma>'. \<Sigma> \<in> output_to_state out \<gamma> \<sigma> \<Longrightarrow> lift_rel_state (\<sqsubseteq>\<^sub>\<nu>) \<Sigma>' \<Sigma> \<Longrightarrow> 
    \<Sigma>' \<in> output_to_state out \<gamma> \<sigma>" 
  proof -
    fix \<gamma> \<sigma> \<Sigma> \<Sigma>'
    assume "\<Sigma> \<in> output_to_state out \<gamma> \<sigma>" and "lift_rel_state (\<sqsubseteq>\<^sub>\<nu>) \<Sigma>' \<Sigma>"
    thus "\<Sigma>' \<in> output_to_state out \<gamma> \<sigma>"
      by (induction out \<gamma> \<sigma> rule: output_to_state.induct) 
         (auto simp add: pure\<^sub>\<nu>_def fail_def split: state.splits) 
  qed
  thus ?thesis by (simp add: downwardly_closed_def)
qed

lemma downwardly_closed_apply [simp]: "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (apply f \<nu>s)"
proof (cases f)
  case (VFFunc x a f)
  have "\<And>\<gamma> \<sigma> \<Sigma> \<Sigma>'. (\<exists>out. (\<exists>\<sigma>\<^sub>1. \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> (\<exists>\<nu>s\<^sub>1. list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> 
    ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), out) \<in> fset f)) \<and> \<Sigma> \<in> output_to_state out \<gamma> \<sigma>) \<Longrightarrow> 
    \<Sigma>' \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<Longrightarrow> (\<exists>x. (\<exists>\<sigma>\<^sub>1. \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> (\<exists>\<nu>s\<^sub>1. list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), x) \<in> fset f)) \<and>
    \<Sigma>' \<in> output_to_state x \<gamma> \<sigma>)" 
  proof -
    fix \<gamma> \<sigma> \<Sigma> \<Sigma>'
    assume "\<exists>out. (\<exists>\<sigma>\<^sub>1. \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> (\<exists>\<nu>s\<^sub>1. list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), out) \<in> fset f)) \<and>
      \<Sigma> \<in> output_to_state out \<gamma> \<sigma>"
    then obtain out \<sigma>\<^sub>1 \<nu>s\<^sub>1 where "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), out) \<in> fset f \<and>
      \<Sigma> \<in> output_to_state out \<gamma> \<sigma>" by auto
    moreover assume "\<Sigma>' \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
    moreover have "downwardly_closed (\<sqsubseteq>\<^sub>\<nu>) (output_to_state out)" by simp
    ultimately have "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), out) \<in> fset f \<and>
      \<Sigma>' \<in> output_to_state out \<gamma> \<sigma>" by (auto simp add: downwardly_closed_def)
    thus "\<exists>x. (\<exists>\<sigma>\<^sub>1. \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> (\<exists>\<nu>s\<^sub>1. list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s\<^sub>1 \<nu>s \<and> ((\<gamma>, \<sigma>\<^sub>1, \<nu>s\<^sub>1), x) \<in> fset f)) \<and>
      \<Sigma>' \<in> output_to_state x \<gamma> \<sigma>" by (auto simp add: downwardly_closed_def)
  qed
  with VFFunc show ?thesis by (simp add: downwardly_closed_def)
qed

end