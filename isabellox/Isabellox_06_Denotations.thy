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

definition combine_state :: "output \<Rightarrow> 'a state set \<Rightarrow> 'a state set" (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> \<Sigma> \<equiv> combine_state' \<omega> ` \<Sigma>"

text \<open>We have to extend our definedness ordering one more time, to cover program states. As with 
memories, we define a generic ordering first and instantiate it on the types we need. If the output
is a failure, we ignore the other components of the state.\<close>

fun lift_rel_state :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a state \<Rightarrow> 'a state \<Rightarrow> bool" where
  "lift_rel_state ord (SuccessState \<nu> \<gamma> \<sigma> \<omega>) (SuccessState \<nu>' \<gamma>' \<sigma>' \<omega>') = 
    (ord \<nu> \<nu>' \<and> \<gamma> = \<gamma>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<and> \<omega> = \<omega>')"
| "lift_rel_state ord (FailureState \<omega>) (FailureState \<omega>') = (\<omega> = \<omega>')"
| "lift_rel_state ord _ _ = False"

lemma lift_rel_state_refl [simp]: "(\<And>x. R x x) \<Longrightarrow> lift_rel_state R \<Sigma> \<Sigma>"
  by (induction \<Sigma>) simp_all

lemma lift_rel_state_antisym [dest, consumes 2]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> 
    lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>1 \<Longrightarrow> (\<And>x y. R x y \<Longrightarrow> R y x \<Longrightarrow> x = y) \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct) auto

lemma lift_re_memory_trans [elim]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>3 \<Longrightarrow> 
    (\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z) \<Longrightarrow>  lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>3"
  by (induction R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 rule: lift_rel_state.induct, induction \<Sigma>\<^sub>3) auto

abbreviation lte_value_state :: "value state \<Rightarrow> value state \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Sigma>" 50) where
  "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>' \<equiv> lift_rel_state (\<sqsubseteq>\<^sub>\<nu>) \<Sigma> \<Sigma>'"

lemma lte_value_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
  by simp

lemma lte_value_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_value_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>\<^sub>3"
  by auto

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

subsection \<open>Denotation functions\<close>

text \<open>The denotations themselves will be similar to the type of function values from last section: a
function \<open>env \<Rightarrow> value memory \<Rightarrow> 'a state set\<close>, for some output type 'a. Values for expressions, 
updated environments for declarations, and so on.\<close>

type_synonym 'a denotation = "env \<Rightarrow> value memory \<Rightarrow> 'a state set"

text \<open>We define a monadic bind operator for denotations: this is the crucial syntactic helper that 
makes our equations next section readable. The bind operator, in particular, aborts after the first
failed state encountered.\<close>

definition pure\<^sub>d :: "'a \<Rightarrow> 'a denotation" where
  "pure\<^sub>d a \<gamma> \<sigma> \<equiv> { SuccessState a \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

definition bind_denote :: "'a denotation \<Rightarrow> ('a \<Rightarrow> 'b denotation) \<Rightarrow> 'b denotation" where
  "bind_denote d f \<gamma> \<sigma> \<equiv> { \<Sigma>. \<exists>s. s \<in> d \<gamma> \<sigma> \<and> (case s of 
      SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<Sigma> \<in> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>'
    | FailureState \<omega> \<Rightarrow> \<Sigma> = FailureState \<omega>) }"

adhoc_overloading Monad_Syntax.bind bind_denote

text \<open>In our denotational equations, we will often need the set of all values no more defined than 
some particular value - that is, its _downward closure_. We embed this into a full denotation.\<close>

definition downward_closure :: "value \<Rightarrow> value denotation" where
  "downward_closure \<nu> \<gamma> \<sigma> \<equiv> { SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

text \<open>We also make a generic failed denotation.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a denotation" where
  "fail err \<gamma> \<sigma> \<equiv> { FailureState ('''', err) }"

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
      Some \<alpha> \<Rightarrow> downward_closure (lookup \<sigma> \<alpha>) \<gamma> \<sigma>
    | None \<Rightarrow> fail (UndefinedVariable x, line) \<gamma> \<sigma>)"

definition global_env\<^sub>\<Sigma> :: "env denotation" where
  "global_env\<^sub>\<Sigma> \<gamma> \<sigma> \<equiv> { SuccessState \<gamma> \<gamma> \<sigma> empty_output }"

definition update_env\<^sub>\<Sigma> :: "string \<Rightarrow> addr \<Rightarrow> unit denotation" where
  "update_env\<^sub>\<Sigma> x \<alpha> \<gamma> \<sigma> \<equiv> { SuccessState () (\<gamma>(x \<mapsto> \<alpha>)) \<sigma> empty_output }"

definition lookup_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value denotation" where
  "lookup_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> { SuccessState (lookup \<sigma> \<alpha>) \<gamma> \<sigma> empty_output }"

definition allocate_mem\<^sub>\<Sigma> :: "(addr \<Rightarrow> value) \<Rightarrow> addr denotation" where
  "allocate_mem\<^sub>\<Sigma> \<nu> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>, \<sigma>') = alloc \<sigma> (\<nu> (next_addr \<sigma>))
    in { SuccessState \<alpha> \<gamma> \<sigma>' empty_output }"

definition allocate_ptr_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> addr denotation" where
  "allocate_ptr_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>', \<sigma>') = alloc_ptr \<sigma> \<alpha>
    in { SuccessState \<alpha>' \<gamma> \<sigma>' empty_output }"

definition output\<^sub>\<Sigma> :: "string \<Rightarrow> unit denotation" where
  "output\<^sub>\<Sigma> s \<gamma> \<sigma> \<equiv> { SuccessState () \<gamma> \<sigma> s }"

definition update_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value \<Rightarrow> unit denotation" where
  "update_mem\<^sub>\<Sigma> \<alpha> \<nu> \<gamma> \<sigma> \<equiv> { SuccessState () \<gamma> (update \<sigma> \<alpha> \<nu>) empty_output }"

primrec state_output :: "'a state \<Rightarrow> output + failure" where
  "state_output (SuccessState \<nu> \<gamma> \<sigma> \<omega>) = Inl \<omega>"
| "state_output (FailureState \<omega>) = Inr \<omega>"

text \<open>And now we can define function application, which will be useful in the full semantics. It's 
a bit messy, thanks to the complexity of the function domain, but the basic idea is: collect all the 
states matching the output of the function when applied to all the states matching the input of the 
function, where "matching" means at least as defined on the input and at _most_ as defined on the 
output. In this way, we can ensure that we don't "create information", but also aren't unduly 
restricted by an underdefined value. (This is covered in more detail in Siek's paper.)\<close>

primrec "apply" :: "function \<Rightarrow> value list \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value state set" where
  "apply (VFFunc x a f) \<nu>s \<gamma> \<sigma> = 
    { SuccessState \<nu>' \<gamma> \<sigma>' \<omega> | \<nu>' \<sigma>' \<omega> \<sigma>\<^sub>1 \<nu>s' \<nu> \<sigma>\<^sub>2. 
      \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> 
      list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s' \<nu>s \<and> 
      ((\<gamma>, \<sigma>\<^sub>1, \<nu>s'), Inl (\<nu>, \<sigma>\<^sub>2, \<omega>)) \<in> fset f \<and> 
      \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> 
      \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 } \<union> 
    { FailureState \<omega> | \<omega> \<sigma>\<^sub>1 \<nu>s'. 
      \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> 
      list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s' \<nu>s \<and> 
      ((\<gamma>, \<sigma>\<^sub>1, \<nu>s'), Inr \<omega>) \<in> fset f }"

end