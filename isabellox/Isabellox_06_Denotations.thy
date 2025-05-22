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
is a failure, we ignore the other components of the state. We also lift definedness over states with 
optional values, states with value lists, and so on.\<close>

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

lemma lift_rel_state_trans [elim]: "lift_rel_state R \<Sigma>\<^sub>1 \<Sigma>\<^sub>2 \<Longrightarrow> lift_rel_state R \<Sigma>\<^sub>2 \<Sigma>\<^sub>3 \<Longrightarrow> 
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

text \<open>We define a monadic bind operator for denotations: this is the crucial syntactic helper that 
makes our equations next section readable. The bind operator, in particular, aborts after the first
failed state encountered.\<close>

definition pure\<^sub>d :: "'a \<Rightarrow> 'a denotation" where
  "pure\<^sub>d a \<gamma> \<sigma> \<equiv> { SuccessState a \<gamma> \<sigma>' empty_output | \<sigma>'. \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

lemma pure\<^sub>d_elem [simp]: "(\<Sigma> \<in> pure\<^sub>d a \<gamma> \<sigma>) = 
    (\<exists>\<sigma>'. \<Sigma> = SuccessState a \<gamma> \<sigma>' empty_output \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>)"
  by (simp add: pure\<^sub>d_def)

definition bind_denote :: "'a denotation \<Rightarrow> ('a \<Rightarrow> 'b denotation) \<Rightarrow> 'b denotation" where
  "bind_denote d f \<gamma> \<sigma> \<equiv> Set.bind (d \<gamma> \<sigma>) (\<lambda>\<Sigma>'. case \<Sigma>' of 
      SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' 
    | FailureState \<omega> \<Rightarrow> { FailureState \<omega> })"

adhoc_overloading Monad_Syntax.bind bind_denote

lemma bind\<^sub>d_elem [simp]: "(\<Sigma> \<in> (d \<bind> f) \<gamma> \<sigma>) = (case \<Sigma> of 
    SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1 \<Rightarrow> 
      \<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
        \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3
  | FailureState \<omega>\<^sub>1 \<Rightarrow> 
      (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> FailureState \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
        \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3) \<or> FailureState \<omega>\<^sub>1 \<in> d \<gamma> \<sigma>)"
proof (cases \<Sigma>)
  case (SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>1)
  have "(\<exists>x \<in> d \<gamma> \<sigma>. case x of SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<Rightarrow> 
    \<exists>\<omega>\<^sub>3. SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3 | FailureState \<omega> \<Rightarrow> False) = 
      (\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
        \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3)"
  proof
    assume "\<exists>x \<in> d \<gamma> \<sigma>. case x of SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<Rightarrow> 
      \<exists>\<omega>\<^sub>3. SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3 | FailureState \<omega> \<Rightarrow> False"
    then obtain x where "x \<in> d \<gamma> \<sigma> \<and> (case x of SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<Rightarrow> 
      \<exists>\<omega>\<^sub>3. SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3 | FailureState \<omega> \<Rightarrow> False)" by auto
    then obtain \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3 where "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> 
      SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3" by (auto split: state.splits)
    thus "\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> SuccessState \<nu>\<^sub>1 \<gamma>\<^sub>1 \<sigma>\<^sub>1 \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
      \<omega>\<^sub>1 = \<omega>\<^sub>2 @ \<omega>\<^sub>3" by blast
  qed (auto split: state.splits)
  with SuccessState show ?thesis by (simp add: bind_denote_def split: state.splits)
next
  case (FailureState \<omega>\<^sub>1)
  have "(\<exists>x \<in> d \<gamma> \<sigma>. case x of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> 
    \<exists>\<omega>''. FailureState \<omega>'' \<in> f \<nu> \<gamma>' \<sigma>' \<and> \<omega>\<^sub>1 = \<omega> \<oplus> \<omega>'' | FailureState \<omega> \<Rightarrow> \<omega>\<^sub>1 = \<omega>) =
      ((\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> 
      (\<exists>\<omega>. FailureState \<omega> \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>)) \<or> FailureState \<omega>\<^sub>1 \<in> d \<gamma> \<sigma>)" 
  proof
    assume "\<exists>x \<in> d \<gamma> \<sigma>. case x of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> 
      \<exists>\<omega>''. FailureState \<omega>'' \<in> f \<nu> \<gamma>' \<sigma>' \<and> \<omega>\<^sub>1 = \<omega> \<oplus> \<omega>'' | FailureState \<omega> \<Rightarrow> \<omega>\<^sub>1 = \<omega>"
    then obtain x where X: "x \<in> d \<gamma> \<sigma> \<and> (case x of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> 
      \<exists>\<omega>''. FailureState \<omega>'' \<in> f \<nu> \<gamma>' \<sigma>' \<and> \<omega>\<^sub>1 = \<omega> \<oplus> \<omega>'' | FailureState \<omega> \<Rightarrow> \<omega>\<^sub>1 = \<omega>)" by auto
    thus "(\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> (\<exists>\<omega>. FailureState \<omega> \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
      \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>)) \<or> FailureState \<omega>\<^sub>1 \<in> d \<gamma> \<sigma>" 
    proof (cases x)
      case (SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2)
      with X obtain \<omega>\<^sub>3 where "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> FailureState \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
        \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3" by auto
      thus ?thesis by blast
    qed simp_all
  next
    assume X: "(\<exists>\<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2. SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> (\<exists>\<omega>. FailureState \<omega> \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> 
      \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>)) \<or> FailureState \<omega>\<^sub>1 \<in> d \<gamma> \<sigma>"
    thus "\<exists>x \<in> d \<gamma> \<sigma>. case x of SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<exists>\<omega>''. FailureState \<omega>'' \<in> f \<nu> \<gamma>' \<sigma>' \<and> 
      \<omega>\<^sub>1 = \<omega> \<oplus> \<omega>'' | FailureState \<omega> \<Rightarrow> \<omega>\<^sub>1 = \<omega>" 
    proof (cases "FailureState \<omega>\<^sub>1 \<in> d \<gamma> \<sigma>")
      case False
      with X obtain \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<omega>\<^sub>3 where "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> 
        FailureState \<omega>\<^sub>3 \<in> f \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<and> \<omega>\<^sub>1 = \<omega>\<^sub>2 \<oplus> \<omega>\<^sub>3" by auto
      hence "SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 \<in> d \<gamma> \<sigma> \<and> (case SuccessState \<nu>\<^sub>2 \<gamma>\<^sub>2 \<sigma>\<^sub>2 \<omega>\<^sub>2 of 
          SuccessState \<nu> \<gamma>' \<sigma>' \<omega> \<Rightarrow> \<exists>\<omega>\<^sub>3. FailureState \<omega>\<^sub>3 \<in> f \<nu> \<gamma>' \<sigma>' \<and> \<omega>\<^sub>1 = \<omega> \<oplus> \<omega>\<^sub>3 
        | FailureState \<omega> \<Rightarrow> \<omega>\<^sub>1 = \<omega>)" by (cases \<omega>\<^sub>3) simp_all
      thus ?thesis by blast
    qed force+
  qed
  with FailureState show ?thesis by (simp add: bind_denote_def split: state.splits)
qed

text \<open>In our denotational equations, we will often need the set of all values no more defined than 
some particular value - that is, its _downward closure_. We embed this into a full denotation.\<close>

definition downward_closure :: "value \<Rightarrow> value denotation" where
  "downward_closure \<nu> \<gamma> \<sigma> \<equiv> { SuccessState \<nu>' \<gamma> \<sigma>' empty_output | \<nu>' \<sigma>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma> }"

lemma downward_closure_elem [simp]: "(\<Sigma> \<in> downward_closure \<nu> \<gamma> \<sigma>) = 
    (\<exists>\<nu>' \<sigma>'. \<Sigma> = SuccessState \<nu>' \<gamma> \<sigma>' empty_output \<and> \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>)"
  by (simp add: downward_closure_def)

text \<open>We also make a generic failed denotation.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a denotation" where
  "fail err \<gamma> \<sigma> \<equiv> { FailureState ('''', err) }"

lemma fail_elem [simp]: "(\<Sigma> \<in> fail err \<gamma> \<sigma>) = (\<Sigma> = FailureState ('''', err))"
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
      Some \<alpha> \<Rightarrow> downward_closure (lookup \<sigma> \<alpha>) \<gamma> \<sigma>
    | None \<Rightarrow> fail (UndefinedVariable x, line) \<gamma> \<sigma>)"

lemma lookup_var_elem [simp]: "(\<Sigma> \<in> lookup_var x \<rho> \<gamma> \<sigma>) = (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> \<Sigma> \<in> downward_closure (lookup \<sigma> \<alpha>) \<gamma> \<sigma>
    | None \<Rightarrow> \<Sigma> \<in> fail (UndefinedVariable (id_name x), id_line x) \<gamma> \<sigma>)"
  by (induction x) (auto split: option.splits)

lemma lookup_var_closed_under_joins [simp]: "\<Sigma>\<^sub>1 \<in> lookup_var x \<rho> \<gamma> \<sigma> \<Longrightarrow> \<Sigma>\<^sub>2 \<in> lookup_var x \<rho> \<gamma> \<sigma> \<Longrightarrow> 
  \<exists>\<Sigma> \<in> lookup_var x \<rho> \<gamma> \<sigma>. \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma> \<and> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> \<Sigma>"
proof rule+
  let ?\<Sigma> = "case (\<gamma> ++ \<rho>) (id_name x) of 
      Some \<alpha> \<Rightarrow> SuccessState (lookup \<sigma> \<alpha>) \<gamma> \<sigma> empty_output 
    | None \<Rightarrow> FailureState ('''', UndefinedVariable (id_name x), id_line x)"
  assume "\<Sigma>\<^sub>1 \<in> lookup_var x \<rho> \<gamma> \<sigma>"
  thus "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma> ?\<Sigma>" by (simp add: map_add_def split: option.splits)
  assume "\<Sigma>\<^sub>2 \<in> lookup_var x \<rho> \<gamma> \<sigma>"
  thus "\<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma> ?\<Sigma>" by (simp add: map_add_def split: option.splits)
  show "?\<Sigma> \<in> lookup_var x \<rho> \<gamma> \<sigma>" by (auto simp add: map_add_def split: option.splits)
qed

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

lemma allocate_mem\<^sub>\<Sigma>_elem [simp]: "(\<Sigma> \<in> allocate_mem\<^sub>\<Sigma> \<nu> \<gamma> \<sigma>) = 
    (\<exists>\<alpha> \<sigma>'. alloc \<sigma> (\<nu> (next_addr \<sigma>)) = (\<alpha>, \<sigma>') \<and> \<Sigma> = SuccessState \<alpha> \<gamma> \<sigma>' empty_output)"
  by (simp add: allocate_mem\<^sub>\<Sigma>_def split: prod.splits)

definition allocate_ptr_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> addr denotation" where
  "allocate_ptr_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>', \<sigma>') = alloc_ptr \<sigma> \<alpha>
    in { SuccessState \<alpha>' \<gamma> \<sigma>' empty_output }"

definition output\<^sub>\<Sigma> :: "string \<Rightarrow> unit denotation" where
  "output\<^sub>\<Sigma> s \<gamma> \<sigma> \<equiv> { SuccessState () \<gamma> \<sigma> s }"

lemma output\<^sub>\<Sigma>_elem [simp]: "(\<Sigma> \<in> output\<^sub>\<Sigma> s \<gamma> \<sigma>) = (\<Sigma> = SuccessState () \<gamma> \<sigma> s)"
  by (simp add: output\<^sub>\<Sigma>_def)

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