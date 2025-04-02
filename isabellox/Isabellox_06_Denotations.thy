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

type_synonym 'a state = "'a \<times> env \<times> value memory \<times> output"

text \<open>We use the output as a proxy for success or failure of the expression (and later, statement, 
declaration, or program) as a whole; since, ultimately, the state and values are discarded and the 
overall meaning of a program is just its output, we can allow the other parts of the dynamic state 
to become anything after the first error, so long as we ignore all further output. In particular, 
and similar to how we evaluated both halves of the short circuit operator before sometimes 
discarding one, we can "continue" evaluating the program, with the output unchanged. This justifies 
our use of the much simpler \<open>'a \<times> value memory \<times> output\<close> rather than, say 
\<open>'a \<times> value memory \<times> string + string \<times> string\<close> (more accurate to what is "really" happening in a 
real implementation, but much more tedious to work with in Isabelle). The left-to-right aborting 
combine operation on states implements this behaviour.\<close>

definition combine_state :: "output \<Rightarrow> 'a state set \<Rightarrow> 'a state set" (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> \<Sigma> \<equiv> (\<lambda>(\<nu>, \<gamma>, \<sigma>, \<omega>'). (\<nu>, \<gamma>, \<sigma>, \<omega> \<oplus> \<omega>')) ` \<Sigma>"

text \<open>We have to extend our definedness ordering one more time, to cover program states. As with 
memories, we define a generic ordering first and instantiate it on the types we need.\<close>

fun lift_rel_state :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a state \<Rightarrow> 'a state \<Rightarrow> bool" where
  "lift_rel_state ord (\<nu>, \<gamma>, \<sigma>, \<omega>) (\<nu>', \<gamma>', \<sigma>', \<omega>') = (ord \<nu> \<nu>' \<and> \<gamma> = \<gamma>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<and> \<omega> = \<omega>')"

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

lemma lte_values_state_refl [simp]: "\<Sigma> \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>"
  by (induction \<Sigma>) simp_all

lemma lte_values_state_antisym [dest, consumes 2]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>1 \<Longrightarrow> \<Sigma>\<^sub>1 = \<Sigma>\<^sub>2"
  by auto

lemma lte_values_state_trans [elim]: "\<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>2 \<Longrightarrow> \<Sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>3 \<Longrightarrow> \<Sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<Sigma>\<^sub>s \<Sigma>\<^sub>3"
  by auto

subsection \<open>Denotation functions\<close>

text \<open>The denotations themselves will be similar to the type of function values from last section: a
function \<open>env \<Rightarrow> value memory \<Rightarrow> 'a state set\<close>, for some output type 'a. Values for expressions, 
updated environments for declarations, and so on.\<close>

type_synonym 'a denotation = "env \<Rightarrow> value memory \<Rightarrow> 'a state set"

text \<open>We define a monadic bind operator for denotations: this is the crucial syntactic helper that 
makes our equations next section readable.\<close>

definition pure\<^sub>d :: "'a \<Rightarrow> 'a denotation" where
  "pure\<^sub>d a \<gamma> \<sigma> \<equiv> { (a, \<gamma>, \<sigma>, empty_output) }"

definition bind_denote :: "'a denotation \<Rightarrow> ('a \<Rightarrow> 'b denotation) \<Rightarrow> 'b denotation" where
  "bind_denote d f \<gamma> \<sigma> \<equiv> { \<Sigma>. \<exists>\<nu> \<gamma>' \<sigma>' \<omega>. (\<nu>, \<gamma>', \<sigma>', \<omega>) \<in> d \<gamma> \<sigma> \<and> \<Sigma> \<in> \<omega> \<Oplus> f \<nu> \<gamma>' \<sigma>' }"

adhoc_overloading Monad_Syntax.bind bind_denote

text \<open>In our denotational equations, we will often need the set of all values no more defined than 
some particular value - that is, its _downward closure_. We embed this into a full denotation.\<close>

definition downward_closure :: "value \<Rightarrow> value denotation" where
  "downward_closure \<nu> \<gamma> \<sigma> \<equiv> { (\<nu>', \<gamma>, \<sigma>, empty_output) | \<nu>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> }"

text \<open>We also make a generic failed denotation. Since, as noted, the other parts of a failed state 
cannot further affect the output, there is no need to give them meaningful values.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a denotation" where
  "fail err \<gamma> \<sigma> \<equiv> { (undefined, \<gamma>, \<sigma>, FailureOut '''' err) }"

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
  "global_env\<^sub>\<Sigma> \<gamma> \<sigma> \<equiv> { (\<gamma>, \<gamma>, \<sigma>, empty_output) }"

definition update_env\<^sub>\<Sigma> :: "string \<Rightarrow> addr \<Rightarrow> unit denotation" where
  "update_env\<^sub>\<Sigma> x \<alpha> \<gamma> \<sigma> \<equiv> { ((), (\<gamma>(x \<mapsto> \<alpha>)), \<sigma>, empty_output) }"

definition lookup_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value denotation" where
  "lookup_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> { ( lookup \<sigma> \<alpha>, \<gamma>, \<sigma>, empty_output) }"

definition allocate_mem\<^sub>\<Sigma> :: "(addr \<Rightarrow> value) \<Rightarrow> addr denotation" where
  "allocate_mem\<^sub>\<Sigma> \<nu> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>, \<sigma>') = alloc \<sigma> (\<nu> (next_addr \<sigma>))
    in { (\<alpha>, \<gamma>, \<sigma>', empty_output) }"

definition allocate_ptr_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> addr denotation" where
  "allocate_ptr_mem\<^sub>\<Sigma> \<alpha> \<gamma> \<sigma> \<equiv> 
    let (\<alpha>', \<sigma>') = alloc_ptr \<sigma> \<alpha>
    in { (\<alpha>', \<gamma>, \<sigma>', empty_output) }"

definition output\<^sub>\<Sigma> :: "string \<Rightarrow> unit denotation" where
  "output\<^sub>\<Sigma> s \<gamma> \<sigma> \<equiv> { ((), \<gamma>, \<sigma>, SuccessOut s) }"

definition downward_closure2 :: "value \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value state set" where
  "downward_closure2 \<nu> \<gamma> \<sigma> \<equiv> { (\<nu>', \<gamma>, \<sigma>, empty_output) | \<nu>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> }"

definition update_mem\<^sub>\<Sigma> :: "addr \<Rightarrow> value \<Rightarrow> unit denotation" where
  "update_mem\<^sub>\<Sigma> \<alpha> \<nu> \<gamma> \<sigma> \<equiv> { ((), \<gamma>, update \<sigma> \<alpha> \<nu>, empty_output) }"

definition fail2 :: "runtime_error \<times> nat \<Rightarrow> 'a state set" where
  "fail2 err \<equiv> { (undefined, undefined, undefined, FailureOut '''' err) }"

end