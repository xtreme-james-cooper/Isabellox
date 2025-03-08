theory ExampleElementaryDomain
  imports "HOL-Library.FSet"
begin

text \<open>The sorts of values we can have are the same as the \<open>Value\<close> subclasses in jlox: nil, booleans, 
doubles, strings, functions, classes, and object instances. This makes sense, since the sorts of 
values _are_ user-visible and so should be reflected in any implementation.\<close> 

text \<open>We would, of course, like to have the function value constructor take a \<open>value list \<Rightarrow> value\<close> 
argument to represent the meaning of the function, but Isabelle - correctly - doesn't allow such 
inconsistent recursive types. Domain theory was invented to deal with exactly this issue, but it's 
quite complex and even then it's still its own issue to make Isabelle accept it as terminating. 
Fortunately, there's a paper from 2017 by Jeremy G. Siek ("Revisiting Elementary Denotational 
Semantics", https://arxiv.org/pdf/1707.03762; the underlying Isabelle theories are at 
https://www.isa-afp.org/entries/Decl_Sem_Fun_PL.html) on basically exactly this problem. His 
solution is to encode value-level functions as finite maps - actually, finite sets of 
domain/codomain pairs, because Isabelle \<open>fset\<close>s are convenient to work with - and then use a 
domain-theory-style definedness partial order over the values to ensure we can always make a 
function "more defined" if we need to. This preserves many of the nice features of denotational 
semantics - in particular, compositionality - while still being acceptable to Isabelle's termination 
checker _and_ being relatively simple to work with.\<close>

text \<open>This is still a somewhat technical construction, so we start with a simple (not to say 
well-trodden) example: the untyped lambda calculus. We will define its denotation using this method, 
explaining as we go, and then proceed on to the Lox value domain.\<close>

text \<open>We define the lambda calculus in the usual way: variables, applications, abstractions, and an 
uninterpreted base type of constants. (To avoid contaminating our namespace, we subscript everything 
in this example theory with \<Lambda>.)\<close>

datatype expr\<^sub>\<Lambda> = 
  Var\<^sub>\<Lambda> string
  | Con\<^sub>\<Lambda> int
  | Lam\<^sub>\<Lambda> string expr\<^sub>\<Lambda>
  | App\<^sub>\<Lambda> expr\<^sub>\<Lambda> expr\<^sub>\<Lambda>

text \<open>Our values, therefore, are either the base type or a function: and the functions are 
represented, as noted above, by a finite set of value-value pairs, representing a finite section of 
the function graph.\<close>

datatype val\<^sub>\<Lambda> = 
  VBase\<^sub>\<Lambda> int
  | VFun\<^sub>\<Lambda> "(val\<^sub>\<Lambda> \<times> val\<^sub>\<Lambda>) fset"

text \<open>Because any given \<open>VFun\<^sub>\<Lambda>\<close> represents only a subset of the "actual" function value, we need an
ordering on values representing definedness. For base values this is trivial (each \<open>VBase\<^sub>\<Lambda>\<close> is 
fully-defined and no two are in relation to each other unless they are identical). For function 
values, the order holds in exactly the case that one of them has a set that is a subset of the 
other's; that is, if it is less-defined.\<close>

primrec val\<^sub>\<Lambda>_le :: "val\<^sub>\<Lambda> \<Rightarrow> val\<^sub>\<Lambda> \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<Lambda>" 52) where
  "VBase\<^sub>\<Lambda> k \<sqsubseteq>\<^sub>\<Lambda> \<nu> = (\<nu> = VBase\<^sub>\<Lambda> k)"
| "VFun\<^sub>\<Lambda> f \<sqsubseteq>\<^sub>\<Lambda> \<nu> = (case \<nu> of 
      VBase\<^sub>\<Lambda> k \<Rightarrow> False 
    | VFun\<^sub>\<Lambda> f' \<Rightarrow> fset f \<subseteq> fset f')"

lemma val\<^sub>\<Lambda>_le_VBase\<^sub>\<Lambda>_snd [simp]: "\<nu> \<sqsubseteq>\<^sub>\<Lambda> VBase\<^sub>\<Lambda> k = (\<nu> = VBase\<^sub>\<Lambda> k)"
  by (induction \<nu>) auto

lemma val\<^sub>\<Lambda>_le_VFun\<^sub>\<Lambda>_snd [simp]: "\<nu> \<sqsubseteq>\<^sub>\<Lambda> VFun\<^sub>\<Lambda> f = (\<exists>f'. \<nu> = VFun\<^sub>\<Lambda> f' \<and> fset f' \<subseteq> fset f)"
  by (induction \<nu>) simp_all

text \<open>This relation is obviously not a total order, nor would we want it to be one; but it _is_ a 
partial order, as proven below.\<close>

lemma val\<^sub>\<Lambda>_le_refl [simp]: "\<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>"
  by (induction \<nu>) simp_all

lemma val\<^sub>\<Lambda>_le_antisym [dest, consumes 2]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1 \<Longrightarrow> \<nu>\<^sub>1 = \<nu>\<^sub>2"
  by (induction \<nu>\<^sub>1) (simp_all add: fset_inject split: val\<^sub>\<Lambda>.splits)

lemma val\<^sub>\<Lambda>_le_trans [elim]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3 \<Longrightarrow> \<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3"
  by (induction \<nu>\<^sub>1) (simp_all split: val\<^sub>\<Lambda>.splits)

text \<open>Now the denotation. The meaning of a lambda term is a set of values, each of which represents 
(possibly less-defined) version of the "true" value. Constants are just a singleton set (since 
\<open>VBase\<^sub>\<Lambda>\<close>s are always fully defined). Variables are all the values less defined than (the "downward 
closure of") the value associated with that name in the environment. For abstractions, we get the 
denotation of the body in an environment with the binder bound to some value \<open>\<nu>\<^sub>1\<close>, then zip all such 
pairs up into a \<open>VFun\<^sub>\<Lambda>\<close>. Each individual \<open>VFun\<^sub>\<Lambda>\<close> will be finite, but any given input/output pair 
will be in a \<open>VFun\<^sub>\<Lambda>\<close> somewhere in the set as a whole. Applications are the most complicated. We get 
the function values from the denotation of the operator*, and the argument values from the 
denotation of the operand; then, for each input/output pair in the function where the argument is at 
least as defined as the input, we get the downward closure of the output.\<close>

text \<open>*This, incidentally, explains how we treat terms like \<open>App\<^sub>\<Lambda> (Con\<^sub>\<Lambda> 0) (Con\<^sub>\<Lambda> 1)\<close>; the term is 
legal but since there are no \<open>VFun\<^sub>\<Lambda>\<close>s in the denotation of the operator, the denotation of the whole 
is just \<emptyset>.\<close>

primrec denote\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> (string \<rightharpoonup> val\<^sub>\<Lambda>) \<Rightarrow> val\<^sub>\<Lambda> set" where
  "denote\<^sub>\<Lambda> (Con\<^sub>\<Lambda> k) \<rho> = { VBase\<^sub>\<Lambda> k }" 
| "denote\<^sub>\<Lambda> (Var\<^sub>\<Lambda> x) \<rho> = (case \<rho> x of 
      Some \<nu> \<Rightarrow> { \<nu>'. \<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu> }
    | None \<Rightarrow> {})" 
| "denote\<^sub>\<Lambda> (Lam\<^sub>\<Lambda> x e) \<rho> = { VFun\<^sub>\<Lambda> f | f. \<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1)) }" 
| "denote\<^sub>\<Lambda> (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) \<rho> = 
    { \<nu>\<^sub>3. \<exists>f. VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho> \<and> 
      (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho>. (\<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu>\<^sub>3 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')) }"

text \<open>We said above that the denotation set represents less-defined versions of the "true" value. We 
cannot prove this per se, since the true value is unrepresentable in Isabelle (at least, not without 
formalizing the full Scott-Stratchey domain construction we are trying to avoid). But we can prove 
the weaker facts that the set is downwardly closed (that is, for any value in the set, all the 
less-defined versions of that value are there too) and closed under joins (that is, for any two 
values in the set, there is a third value in the set that is more defined than either of them). This 
should hopefully provide an intuition why the values in the set are all connected in a reasonable 
way by the definedness relation, even if the least upper bound of the set - the "true" denotation we
have been mentioning - is infinitary and thus isn't within it.\<close>

lemma downward_closed [elim]: "\<nu> \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> \<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu> \<Longrightarrow> \<nu>' \<in> denote\<^sub>\<Lambda> e \<rho>"
proof (induction e arbitrary: \<nu> \<nu>')
  case (Lam\<^sub>\<Lambda> x e)
  then obtain f where "\<nu> = VFun\<^sub>\<Lambda> f \<and> (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1)))" by auto
  moreover with Lam\<^sub>\<Lambda> obtain f' where "\<nu>' = VFun\<^sub>\<Lambda> f' \<and> fset f' \<subseteq> fset f" by (auto split: val\<^sub>\<Lambda>.splits)
  ultimately show ?case by auto
next
  case (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2)
  then obtain f \<nu>\<^sub>2 \<nu>\<^sub>2' \<nu>\<^sub>3' where "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho> \<and> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho> \<and> 
    (\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f \<and> \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" by auto
  moreover with App\<^sub>\<Lambda> have "\<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" by auto
  ultimately show ?case by auto
qed (auto split: option.splits)

primrec val\<^sub>\<Lambda>_join :: "val\<^sub>\<Lambda> \<Rightarrow> val\<^sub>\<Lambda> \<rightharpoonup> val\<^sub>\<Lambda>" (infix "\<squnion>\<^sub>\<Lambda>" 65) where
  "VBase\<^sub>\<Lambda> k \<squnion>\<^sub>\<Lambda> \<nu> = (case \<nu> of 
      VBase\<^sub>\<Lambda> m \<Rightarrow> if k = m then Some (VBase\<^sub>\<Lambda> k) else None
    | VFun\<^sub>\<Lambda> f' \<Rightarrow> None)"
| "VFun\<^sub>\<Lambda> f \<squnion>\<^sub>\<Lambda> \<nu> = (case \<nu> of 
      VBase\<^sub>\<Lambda> k \<Rightarrow> None 
    | VFun\<^sub>\<Lambda> f' \<Rightarrow> Some (VFun\<^sub>\<Lambda> (f |\<union>| f')))"

lemma val\<^sub>\<Lambda>_join_is_upper_bound [simp]: "\<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<Longrightarrow> \<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu> \<and> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>"
  by (induction \<nu>\<^sub>1) (auto split: val\<^sub>\<Lambda>.splits if_splits)

lemma val\<^sub>\<Lambda>_join_is_least_upper_bound [simp]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu> \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu> \<Longrightarrow> 
    \<exists>\<nu>'. \<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu>' \<and> \<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu>"
  by (induction \<nu>) auto

lemma closed_under_joins [elim]: "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> 
  \<exists>\<nu>. \<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e \<rho>"
proof (induction e arbitrary: \<nu>\<^sub>1 \<nu>\<^sub>2 \<rho>)
  case (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2)
  then obtain f\<^sub>1\<^sub>1 \<nu>\<^sub>1\<^sub>2 \<nu>\<^sub>1\<^sub>2' \<nu>\<^sub>1\<^sub>1' where F1: "VFun\<^sub>\<Lambda> f\<^sub>1\<^sub>1 \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho> \<and> \<nu>\<^sub>1\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho> \<and> 
    (\<nu>\<^sub>1\<^sub>2', \<nu>\<^sub>1\<^sub>1') \<in> fset f\<^sub>1\<^sub>1 \<and> \<nu>\<^sub>1\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1\<^sub>2 \<and> \<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1\<^sub>1'" by auto
  from App\<^sub>\<Lambda> obtain f\<^sub>2\<^sub>1 \<nu>\<^sub>2\<^sub>2 \<nu>\<^sub>2\<^sub>2' \<nu>\<^sub>2\<^sub>1' where F2: "VFun\<^sub>\<Lambda> f\<^sub>2\<^sub>1 \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho> \<and> \<nu>\<^sub>2\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho> \<and> 
    (\<nu>\<^sub>2\<^sub>2', \<nu>\<^sub>2\<^sub>1') \<in> fset f\<^sub>2\<^sub>1 \<and> \<nu>\<^sub>2\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2\<^sub>2 \<and> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2\<^sub>1'" by auto
  from App\<^sub>\<Lambda> F1 F2 obtain \<nu>\<^sub>1' where "VFun\<^sub>\<Lambda> f\<^sub>1\<^sub>1 \<squnion>\<^sub>\<Lambda> VFun\<^sub>\<Lambda> f\<^sub>2\<^sub>1 = Some \<nu>\<^sub>1' \<and> \<nu>\<^sub>1' \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho>" by blast
  hence V1: "VFun\<^sub>\<Lambda> (f\<^sub>1\<^sub>1 |\<union>| f\<^sub>2\<^sub>1) \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho>" by simp
  from App\<^sub>\<Lambda> F1 F2 obtain \<nu>\<^sub>2' where V2: "\<nu>\<^sub>1\<^sub>2 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2\<^sub>2 = Some \<nu>\<^sub>2' \<and> \<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho>" by blast




  have "\<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some x\<nu> \<and> 
    VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 \<rho> \<and> 
    x\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 \<rho> \<and> 
    (x\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f \<and> 
    x\<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> x\<nu>\<^sub>2 \<and> 
    x\<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" by simp
  then show ?case by auto
qed (auto split: option.splits)

text \<open>To try out the semantics a bit, we now define a big-step operational semantics for the lambda 
calculus and prove the equivalence of the two semantics. The operational semantics will use 
substitution, so we have to define the usual helpers for capture-avoidance.\<close>

primrec vars\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> string set" where
  "vars\<^sub>\<Lambda> (Con\<^sub>\<Lambda> k) = {}"
| "vars\<^sub>\<Lambda> (Var\<^sub>\<Lambda> x) = {x}"
| "vars\<^sub>\<Lambda> (Lam\<^sub>\<Lambda> x e) = insert x (vars\<^sub>\<Lambda> e)"
| "vars\<^sub>\<Lambda> (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = vars\<^sub>\<Lambda> e\<^sub>1 \<union> vars\<^sub>\<Lambda> e\<^sub>2"

fun swap_var\<^sub>\<Lambda> :: "string \<Rightarrow> string \<Rightarrow> expr\<^sub>\<Lambda> \<Rightarrow> expr\<^sub>\<Lambda>" where
  "swap_var\<^sub>\<Lambda> x' x (Con\<^sub>\<Lambda> k) = Con\<^sub>\<Lambda> k"
| "swap_var\<^sub>\<Lambda> x' x (Var\<^sub>\<Lambda> y) = Var\<^sub>\<Lambda> (if x = y then x' else y)"
| "swap_var\<^sub>\<Lambda> x' x (Lam\<^sub>\<Lambda> y e) = Lam\<^sub>\<Lambda> y (if x = y then e else swap_var\<^sub>\<Lambda> x' x e)"
| "swap_var\<^sub>\<Lambda> x' x (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = App\<^sub>\<Lambda> (swap_var\<^sub>\<Lambda> x' x e\<^sub>1) (swap_var\<^sub>\<Lambda> x' x e\<^sub>2)"

lemma size_swap_var\<^sub>\<Lambda> [simp]: "size (swap_var\<^sub>\<Lambda> x' x e) = size e"
  by (induction e) simp_all

fun subst\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> string \<Rightarrow> expr\<^sub>\<Lambda> \<Rightarrow> expr\<^sub>\<Lambda>" where
  "subst\<^sub>\<Lambda> e' x (Con\<^sub>\<Lambda> k) = Con\<^sub>\<Lambda> k"
| "subst\<^sub>\<Lambda> e' x (Var\<^sub>\<Lambda> y) = (if x = y then e' else Var\<^sub>\<Lambda> y)"
| "subst\<^sub>\<Lambda> e' x (Lam\<^sub>\<Lambda> y e) = (
      let z = SOME z. z \<noteq> x \<and> z \<notin> vars\<^sub>\<Lambda> e' \<and> z \<notin> vars\<^sub>\<Lambda> e
      in Lam\<^sub>\<Lambda> z (subst\<^sub>\<Lambda> e' x (swap_var\<^sub>\<Lambda> z y e)))"
| "subst\<^sub>\<Lambda> e' x (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = App\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>1) (subst\<^sub>\<Lambda> e' x e\<^sub>2)"

text \<open>With our capture-avoiding \<open>subst\<^sub>\<Lambda>\<close> in hand, the evaluation relation is simple.\<close>

inductive evaluate\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> expr\<^sub>\<Lambda> \<Rightarrow> bool" (infix "\<Down>\<^sub>\<Lambda>" 50) where
  ev_con\<^sub>\<Lambda>: "Con\<^sub>\<Lambda> k \<Down>\<^sub>\<Lambda> Con\<^sub>\<Lambda> k"
| ev_app\<^sub>\<Lambda>: "e\<^sub>1 \<Down>\<^sub>\<Lambda> Lam\<^sub>\<Lambda> x e\<^sub>1' \<Longrightarrow> e\<^sub>2 \<Down>\<^sub>\<Lambda> e\<^sub>2' \<Longrightarrow> subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1' \<Down>\<^sub>\<Lambda> e \<Longrightarrow> App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2 \<Down>\<^sub>\<Lambda> e"
| ev_lam\<^sub>\<Lambda>: "Lam\<^sub>\<Lambda> x e \<Down>\<^sub>\<Lambda> Lam\<^sub>\<Lambda> x e"

text \<open>Before we can show its equivalence to the denotational semantics, we need to prove some lemmas
about the denotation of the operations first. Swapping variables in the expression is the same as 
swapping them the other way in the environment.\<close>

lemma swap_var\<^sub>\<Lambda>_lemma [simp]: "x \<noteq> y \<Longrightarrow> (\<rho>(y \<mapsto> \<nu>\<^sub>1))(x := \<rho> z) = \<rho>(x := \<rho> z)(y \<mapsto> \<nu>\<^sub>1)"
  by auto

lemma denote\<^sub>\<Lambda>_swap_var\<^sub>\<Lambda> [simp]: "x' \<notin> vars\<^sub>\<Lambda> e \<Longrightarrow> 
    denote\<^sub>\<Lambda> (swap_var\<^sub>\<Lambda> x' x e) \<rho> = denote\<^sub>\<Lambda> e (\<rho>(x := \<rho> x'))"
  by (induction e arbitrary: \<rho>) simp_all

text \<open>The denotation of a substitution is the same as substituting into the environment.\<close>

lemma denote\<^sub>\<Lambda>_subst\<^sub>\<Lambda> [simp]: "denote\<^sub>\<Lambda> e' \<rho> \<noteq> {} \<Longrightarrow> 
  denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e) \<rho> = 
    { \<nu>. \<exists>f. \<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3' \<and>
       (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1))) }"
proof (induction e' x e arbitrary: \<rho> rule: subst\<^sub>\<Lambda>.induct)
  case (1 e' x k)
  then show ?case by simp
next
  case (2 e' x y)
  then show ?case by simp
next
  case (3 e' x y e)
  then show ?case by simp
next
  case (4 e' x e\<^sub>1 e\<^sub>2)
  then show ?case by simp
qed

text \<open>And we can prove the correctness of our operational semantics with respect to the denotational
one: all evaluable terms have denotations, and evaluation does not change the denotation of a term.\<close>

theorem eval_means_denote [simp]: "e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow> denote\<^sub>\<Lambda> e' \<rho> \<noteq> {}"
proof (induction e e' rule: evaluate\<^sub>\<Lambda>.induct)
  case (ev_lam\<^sub>\<Lambda> x e)
  then show ?case using bot_fset.rep_eq by fastforce+
qed simp_all

theorem evaluation_correctness: "e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow> denote\<^sub>\<Lambda> e \<rho> = denote\<^sub>\<Lambda> e' \<rho>"
proof (induction e e' rule: evaluate\<^sub>\<Lambda>.induct)
  case (ev_app\<^sub>\<Lambda> e\<^sub>1 x e\<^sub>1' e\<^sub>2 e\<^sub>2' e)
  hence "denote\<^sub>\<Lambda> e\<^sub>2' \<rho> \<noteq> {}" by simp
  hence "\<And>\<nu>. \<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1') \<rho> = 
     (\<exists>f. \<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3' \<and>
       (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))))" by simp
  with ev_app\<^sub>\<Lambda> show ?case by auto auto
qed simp_all

end