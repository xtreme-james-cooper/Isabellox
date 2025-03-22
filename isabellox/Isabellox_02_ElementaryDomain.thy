theory Isabellox_02_ElementaryDomain
  imports "HOL-Library.FSet" Isabellox_01_DenotationalSemantics
begin

subsection \<open>Lambda Calculus\<close>

text \<open>That was a lot of theoretical scaffolding to write a while loop, but at least we only have to
do it once, right? Well, unfortunately not. To see why, let's look at another simple Turing-complete
language: the untyped lambda calculus.\<close>

text \<open>The lambda calculus is basically an _extremely_ cut-down functional programming language, with
only three kinds of expression: variables (\<open>x\<close>), function application \<open>(e\<^sub>1 e\<^sub>2)\<close>, and function 
abstraction (\<open>\<lambda>x. e\<close>, hence the name lambda calculus). The only operation is _beta reduction_, that 
is, substituting an argument into the body of an applied lambda-abstraction: 
\<open>((\<lambda>x. e\<^sub>1) e\<^sub>2) \<rightarrow>\<^sub>\<beta> e\<^sub>1[x:=e\<^sub>2]\<close>. There's a subtlety with this: in the application \<open>((\<lambda>y. (\<lambda>x. x y)) x)\<close>, 
we _don't_ want to do a simple textual substitution, because we would then get \<open>\<lambda>x. x x\<close>, and the 
outside x has been "captured" by the inner lambda. Instead, we first rename the inner lambda to a 
fresh variable, z say, and _then_ substitute, producing \<open>\<lambda>z. z x\<close>. With this operation (
"capture-avoiding" substitution) we have a small but Turing-complete language.\<close>

text \<open>In the actual implementation, we also add an uninterpreted base type, just to make our domain 
a little less degenerate. (To avoid contaminating our namespace, we subscript everything in this 
example theory with \<Lambda>.)\<close>

datatype expr\<^sub>\<Lambda> = 
  Var\<^sub>\<Lambda> string
  | Con\<^sub>\<Lambda> int
  | Lam\<^sub>\<Lambda> string expr\<^sub>\<Lambda>
  | App\<^sub>\<Lambda> expr\<^sub>\<Lambda> expr\<^sub>\<Lambda>

text \<open>A lambda expression has a set of free variables, and all expressions except applications are
already in normal form.\<close>

primrec free_vars\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> string fset" where
  "free_vars\<^sub>\<Lambda> (Con\<^sub>\<Lambda> k) = {||}"
| "free_vars\<^sub>\<Lambda> (Var\<^sub>\<Lambda> x) = finsert x {||}"
| "free_vars\<^sub>\<Lambda> (Lam\<^sub>\<Lambda> x e) = free_vars\<^sub>\<Lambda> e |-| finsert x {||}"
| "free_vars\<^sub>\<Lambda> (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = free_vars\<^sub>\<Lambda> e\<^sub>1 |\<union>| free_vars\<^sub>\<Lambda> e\<^sub>2"

primrec normal_form\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> bool" where
  "normal_form\<^sub>\<Lambda> (Con\<^sub>\<Lambda> k) = True"
| "normal_form\<^sub>\<Lambda> (Var\<^sub>\<Lambda> x) = True"
| "normal_form\<^sub>\<Lambda> (Lam\<^sub>\<Lambda> x e) = True"
| "normal_form\<^sub>\<Lambda> (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = False"

text \<open>We now define capture-avoiding substitution. This doesn't use a simple recursion pattern - 
renaming every binder means we stack up a lot of nested recursive substitutions - so we have to 
manually prove termination.\<close>

definition fresh_var :: "string fset \<Rightarrow> string" where
  "fresh_var xs \<equiv> replicate (Suc (fMax (length |`| xs))) (CHR ''x'')"

lemma fresh_is_fresh [simp]: "fresh_var xs |\<notin>| xs" 
proof (unfold fresh_var_def, rule)
  assume "replicate (Suc (fMax (length |`| xs))) (CHR ''x'') |\<in>| xs" 
  hence "length (replicate (Suc (fMax (length |`| xs))) (CHR ''x'')) |\<in>| length |`| xs" by blast
  hence "Suc (fMax (length |`| xs)) |\<in>| length |`| xs" by simp
  thus False using Suc_n_not_le_n fMax_ge by blast
qed

function subst\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> string \<Rightarrow> expr\<^sub>\<Lambda> \<Rightarrow> expr\<^sub>\<Lambda>" where
  "subst\<^sub>\<Lambda> e' x (Con\<^sub>\<Lambda> k) = Con\<^sub>\<Lambda> k"
| "subst\<^sub>\<Lambda> e' x (Var\<^sub>\<Lambda> y) = (if x = y then e' else Var\<^sub>\<Lambda> y)"
| "subst\<^sub>\<Lambda> e' x (Lam\<^sub>\<Lambda> y e) = (
    let z = fresh_var (finsert x (free_vars\<^sub>\<Lambda> e' |\<union>| free_vars\<^sub>\<Lambda> e))
    in Lam\<^sub>\<Lambda> z (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> z) y e)))"
| "subst\<^sub>\<Lambda> e' x (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2) = App\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>1) (subst\<^sub>\<Lambda> e' x e\<^sub>2)"
  by pat_completeness auto

lemma size_subst\<^sub>\<Lambda>_var [simp]: "subst\<^sub>\<Lambda>_dom ((Var\<^sub>\<Lambda> x), y, e) \<Longrightarrow> size (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> x) y e) = size e"
  by (induction "Var\<^sub>\<Lambda> x" y e arbitrary: x rule: subst\<^sub>\<Lambda>.pinduct) 
     (simp_all add: subst\<^sub>\<Lambda>.psimps Let_def)

termination subst\<^sub>\<Lambda>
  by (relation "measure (size \<circ> snd \<circ> snd)") simp_all

text \<open>With our capture-avoiding \<open>subst\<^sub>\<Lambda>\<close> in hand, the evaluation relation is simple.\<close>

inductive evaluate\<^sub>\<Lambda> :: "expr\<^sub>\<Lambda> \<Rightarrow> expr\<^sub>\<Lambda> \<Rightarrow> bool" (infix "\<Down>\<^sub>\<Lambda>" 50) where
  ev_con\<^sub>\<Lambda>: "Con\<^sub>\<Lambda> k \<Down>\<^sub>\<Lambda> Con\<^sub>\<Lambda> k"
| ev_app\<^sub>\<Lambda>: "e\<^sub>1 \<Down>\<^sub>\<Lambda> Lam\<^sub>\<Lambda> x e\<^sub>1' \<Longrightarrow> e\<^sub>2 \<Down>\<^sub>\<Lambda> e\<^sub>2' \<Longrightarrow> subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1' \<Down>\<^sub>\<Lambda> e \<Longrightarrow> App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2 \<Down>\<^sub>\<Lambda> e"
| ev_lam\<^sub>\<Lambda>: "Lam\<^sub>\<Lambda> x e \<Down>\<^sub>\<Lambda> Lam\<^sub>\<Lambda> x e"

theorem evaluate\<^sub>\<Lambda>_to_normal_form [elim]: "e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow> normal_form\<^sub>\<Lambda> e'" 
  by (induction e e' rule: evaluate\<^sub>\<Lambda>.induct) simp_all







text \<open>We would, of course, like to have the function value constructor take a \<open>value list \<Rightarrow> value\<close> 
argument to represent the meaning of the function, but Isabelle - correctly - doesn't allow such 
inconsistent recursive types. Domain theory was invented to deal with exactly this issue, but it's 
quite complex and even then it's still its own whole can of worms to make Isabelle accept it as 
terminating. Fortunately, there's a paper from 2017 by Jeremy G. Siek ("Revisiting Elementary 
Denotational Semantics", https://arxiv.org/pdf/1707.03762; the underlying Isabelle theories are at 
https://www.isa-afp.org/entries/Decl_Sem_Fun_PL.html) on basically exactly this problem. His 
solution is to encode value-level functions as finite maps - actually, finite sets of 
domain/codomain pairs, because Isabelle \<open>fset\<close>s are convenient to work with - and then use a 
domain-theory-style definedness partial order over the values to ensure we can always make a 
function "more defined" if we need to. This preserves many of the nice features of denotational 
semantics - in particular, compositionality - while still being acceptable to Isabelle's termination 
checker _and_ being relatively simple to work with.\<close>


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
partial order, as we now prove.\<close>

lemma val\<^sub>\<Lambda>_le_refl [simp]: "\<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>"
  by (induction \<nu>) simp_all

lemma val\<^sub>\<Lambda>_le_antisym [dest, consumes 2]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1 \<Longrightarrow> \<nu>\<^sub>1 = \<nu>\<^sub>2"
  by (induction \<nu>\<^sub>1) (simp_all add: fset_inject split: val\<^sub>\<Lambda>.splits)

lemma val\<^sub>\<Lambda>_le_trans [elim]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3 \<Longrightarrow> \<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3"
  by (induction \<nu>\<^sub>1) (simp_all split: val\<^sub>\<Lambda>.splits)

text \<open>Now the denotation. The meaning of a lambda term is a set of values, each of which represents 
a (possibly less-defined) version of the "true" value. Constants are just a singleton set (since 
\<open>VBase\<^sub>\<Lambda>\<close>s are always fully defined). Variables are all the values less defined than (the "downward 
closure of") the value associated with that name in the environment. For abstractions, we get the 
denotation of the body in an environment with the binder bound to some value \<open>\<nu>\<^sub>1\<close>, then zip all such 
pairs up into a \<open>VFun\<^sub>\<Lambda>\<close>. Each individual \<open>VFun\<^sub>\<Lambda>\<close> will be finite, but as we will show any given 
input/output pair will be in a \<open>VFun\<^sub>\<Lambda>\<close> somewhere in the set as a whole. Applications are the most 
complicated. We get the function values from the denotation of the operator*, and the argument 
values from the denotation of the operand; then, for each input/output pair in the function where 
the argument is at least as defined as the input, we take the downward closure of the output.\<close>

text \<open>*This, incidentally, explains how we treat terms like \<open>App\<^sub>\<Lambda> (Con\<^sub>\<Lambda> 0) (Con\<^sub>\<Lambda> 1)\<close>; the term is 
legal but since there are no \<open>VFun\<^sub>\<Lambda>\<close>s in the denotation of the operator, the denotation of the whole 
is just \<open>\<emptyset>\<close>.\<close>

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
values in the set*, there is a third value in the set that is more defined than either of them). 
This should hopefully provide an intuition why the values in the set are all connected in a 
reasonable way by the definedness relation, even if the least upper bound of the set - the "true" 
denotation we have been mentioning - is infinitary and thus isn't within it.\<close>

text \<open>*Technically, we only prove this for expressions in normal form. When we prove our evaluation 
relation later, we'll be able to extend this to all evaluable expressions.\<close>

text \<open>A simpler analogy for what's going on here: we want to represent the infinite list 
\<open>[0, 1, 2,...]\<close> in Isabelle, which does not permit infinite lists. So instead we take the infinite 
_set_ \<open>{ [0 ..< n] | n. True }\<close>: each member of the set is a finite list, but it is easy to 
approximate the n-length prefix of the infinite list to any given n, since you can always find a 
list in the set that includes n and all numbers below it. Our \<open>val\<^sub>\<Lambda>\<close> domain has a more complex but 
essentially similar property.\<close>

lemma downward_closed [simp]: "\<nu> \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> \<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu> \<Longrightarrow> \<nu>' \<in> denote\<^sub>\<Lambda> e \<rho>"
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

lemma normal_forms_closed_under_joins [elim]: "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> 
    normal_form\<^sub>\<Lambda> e \<Longrightarrow> \<exists>\<nu>. \<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e \<rho>"
  by (induction e arbitrary: \<nu>\<^sub>1 \<nu>\<^sub>2 \<rho>) (auto split: option.splits)

text \<open>We also prove some lemmas we'll need below: extending an environment with fresh variables 
doesn't change the denotation, and making part of the environment more defined cannot reduce the 
denotation.\<close>

lemma denote\<^sub>\<Lambda>_fresh [simp]: "x |\<notin>| free_vars\<^sub>\<Lambda> e \<Longrightarrow> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>)) = denote\<^sub>\<Lambda> e \<rho>" 
proof (induction e arbitrary: \<rho>)
  case (Lam\<^sub>\<Lambda> y e)
  thus ?case
  proof (cases "x = y")
    case True
    hence "\<And>\<nu>'. denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>, y \<mapsto> \<nu>')) = denote\<^sub>\<Lambda> e (\<rho>(y \<mapsto> \<nu>'))" by simp
    thus ?thesis by (simp add: fun_upd_def)
  next
    case False
    with Lam\<^sub>\<Lambda> have "\<And>\<nu>'. denote\<^sub>\<Lambda> e (\<rho>(y \<mapsto> \<nu>', x \<mapsto> \<nu>)) = denote\<^sub>\<Lambda> e (\<rho>(y \<mapsto> \<nu>'))"
      by (simp add: fun_upd_def)
    with False have "\<And>\<nu>'. denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>, y \<mapsto> \<nu>')) = denote\<^sub>\<Lambda> e (\<rho>(y \<mapsto> \<nu>'))" 
      by (metis fun_upd_twist)
    thus ?thesis by (simp add: fun_upd_def)
  qed
qed simp_all

lemma denote\<^sub>\<Lambda>_fresh_below2 [simp]: "x |\<notin>| free_vars\<^sub>\<Lambda> e \<Longrightarrow> 
    denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>, y \<mapsto> \<nu>\<^sub>1, z \<mapsto> \<nu>\<^sub>2)) = denote\<^sub>\<Lambda> e (\<rho>(y \<mapsto> \<nu>\<^sub>1, z \<mapsto> \<nu>\<^sub>2))" 
  by (cases "x = y \<or> x = z") (fastforce, metis fun_upd_twist denote\<^sub>\<Lambda>_fresh)

lemma denote\<^sub>\<Lambda>_env_monotonic [elim]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1)) \<Longrightarrow> 
  \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2))"
proof (induction e arbitrary: \<nu> \<rho>)
  case (Lam\<^sub>\<Lambda> y e)
  then obtain f where F: "\<nu> = VFun\<^sub>\<Lambda> f \<and> 
    (\<forall>(\<nu>\<^sub>1', \<nu>\<^sub>2') \<in> fset f. \<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1, y \<mapsto> \<nu>\<^sub>1')))" by (auto simp add: fun_upd_def)
  have "\<And>\<nu>\<^sub>1' \<nu>\<^sub>2'. (\<nu>\<^sub>1', \<nu>\<^sub>2') \<in> fset f \<Longrightarrow> \<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2, y \<mapsto> \<nu>\<^sub>1'))" 
  proof -
    fix \<nu>\<^sub>1' \<nu>\<^sub>2'
    assume "(\<nu>\<^sub>1', \<nu>\<^sub>2') \<in> fset f" 
    with F have "\<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1, y \<mapsto> \<nu>\<^sub>1'))" by auto
    moreover from Lam\<^sub>\<Lambda> have "x \<noteq> y \<Longrightarrow> \<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1, y \<mapsto> \<nu>\<^sub>1')) \<Longrightarrow> 
      \<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2, y \<mapsto> \<nu>\<^sub>1'))" by (metis fun_upd_twist)
    ultimately show "\<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2, y \<mapsto> \<nu>\<^sub>1'))" by (cases "x = y") simp_all
  qed
  with F show ?case by (auto simp add: fun_upd_def)
next
  case (App\<^sub>\<Lambda> e\<^sub>1 e\<^sub>2)
  moreover then obtain f \<nu>\<^sub>3 \<nu>\<^sub>3' \<nu>\<^sub>4' where "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>\<^sub>1)) \<and> 
    \<nu>\<^sub>3 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>\<^sub>1)) \<and> (\<nu>\<^sub>3', \<nu>\<^sub>4') \<in> fset f \<and> \<nu>\<^sub>3' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>4'" 
      by (auto simp add: fun_upd_def)
  ultimately have "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>\<^sub>2)) \<and> \<nu>\<^sub>3 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>\<^sub>2)) \<and> 
    (\<nu>\<^sub>3', \<nu>\<^sub>4') \<in> fset f \<and> \<nu>\<^sub>3' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>4'" by blast
  thus ?case by (auto simp add: fun_upd_def)
qed (auto split: if_splits)

lemma denote\<^sub>\<Lambda>_env_monotonic2 [elim]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<Longrightarrow> \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>1, y \<mapsto> \<nu>')) \<Longrightarrow> 
    \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2, y \<mapsto> \<nu>'))"
  by (cases "x = y") (simp, smt denote\<^sub>\<Lambda>_env_monotonic fun_upd_twist)

text \<open>Before we can show its equivalence to the denotational semantics, we need to prove a lemma
about the denotation of the substitution operation first: it is the same as substituting into the 
environment.\<close>

lemma denote\<^sub>\<Lambda>_subst\<^sub>\<Lambda> [simp]: "\<nu>' \<in> denote\<^sub>\<Lambda> e' \<rho> \<Longrightarrow> \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>')) \<Longrightarrow>
  \<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e) \<rho>"
proof (induction e' x e arbitrary: \<nu>' \<nu> \<rho> rule: subst\<^sub>\<Lambda>.induct)
  case (3 e' x y e)
  then obtain f where F: "\<nu> = VFun\<^sub>\<Lambda> f \<and> (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>', y \<mapsto> \<nu>\<^sub>1)))" 
    by (auto simp add: fun_upd_def)
  let ?z = "fresh_var (finsert x (free_vars\<^sub>\<Lambda> e' |\<union>| free_vars\<^sub>\<Lambda> e))"
  have Z: "?z \<noteq> x \<and> ?z |\<notin>| free_vars\<^sub>\<Lambda> e' \<and> ?z |\<notin>| free_vars\<^sub>\<Lambda> e" using fresh_is_fresh by blast
  have "\<And>\<nu>\<^sub>1 \<nu>\<^sub>2. (\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f \<Longrightarrow> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1))"
  proof -
    fix \<nu>\<^sub>1 \<nu>\<^sub>2
    assume "(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f"
    with F have "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>', y \<mapsto> \<nu>\<^sub>1))" by auto
    with Z have A: "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>', y \<mapsto> \<nu>\<^sub>1))" by simp
    from 3 Z have B: "\<nu>' \<in> denote\<^sub>\<Lambda> e' (\<rho>(?z \<mapsto> \<nu>\<^sub>1))" by simp
    from Z have "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>'))" by simp
    with 3 A B show "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1))" by blast
  qed
  with F show ?case by (auto simp add: Let_def)
next
  case (4 e' x e\<^sub>1 e\<^sub>2)
  then obtain f \<nu>\<^sub>2 \<nu>\<^sub>2' \<nu>\<^sub>3' where F: "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>')) \<and> 
    \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>')) \<and> (\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f \<and> \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" 
      by (auto simp add: fun_upd_def)
  moreover with 4 have "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>1) \<rho>" by blast
  moreover from 4 F have "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>2) \<rho>" by blast
  ultimately show ?case by auto
qed (auto split: option.splits if_splits)

lemma denote\<^sub>\<Lambda>_subst\<^sub>\<Lambda>_inv [simp]: "denote\<^sub>\<Lambda> e' \<rho> \<noteq> {} \<Longrightarrow> normal_form\<^sub>\<Lambda> e' \<Longrightarrow> 
  \<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e) \<rho> \<Longrightarrow> \<exists>\<nu>' \<in> denote\<^sub>\<Lambda> e' \<rho>. \<nu> \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>'))"
proof (induction e' x e arbitrary: \<rho> \<nu> rule: subst\<^sub>\<Lambda>.induct)
  case (1 e' x k)
  then show ?case by auto
next
  case (2 e' x y)
  then show ?case by (simp split: if_splits option.splits) fastforce+
next
  case (3 e' x y e)
  let ?z = "fresh_var (finsert x (free_vars\<^sub>\<Lambda> e' |\<union>| free_vars\<^sub>\<Lambda> e))"
  have Z: "?z \<noteq> x \<and> ?z |\<notin>| free_vars\<^sub>\<Lambda> e' \<and> ?z |\<notin>| free_vars\<^sub>\<Lambda> e" using fresh_is_fresh by blast
  from 3 obtain f where F: "\<nu> = VFun\<^sub>\<Lambda> f \<and> (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. 
    \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1)))" by (auto simp add: Let_def)
  hence "\<And>\<nu>\<^sub>1 \<nu>\<^sub>2. (\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f \<Longrightarrow> 
    \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1))" by blast
  hence "\<exists>\<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e' \<rho>. \<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2', y \<mapsto> \<nu>\<^sub>1))" 
  proof (induction f)
    case empty
    from 3 obtain \<nu>\<^sub>1' where "\<nu>\<^sub>1' \<in> denote\<^sub>\<Lambda> e' \<rho>" by blast
    thus ?case by auto
  next
    case (insert \<nu>\<^sub>1\<^sub>2 f)
    from insert(3) have "\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. 
      \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1))" by fastforce
    with insert obtain \<nu>\<^sub>2' where V2': "\<nu>\<^sub>2' \<in> denote\<^sub>\<Lambda> e' \<rho> \<and> 
      (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2', y \<mapsto> \<nu>\<^sub>1)))" by blast
    obtain \<nu>\<^sub>1 \<nu>\<^sub>2 where VV: "\<nu>\<^sub>1\<^sub>2 = (\<nu>\<^sub>1, \<nu>\<^sub>2)" by fastforce
    with insert(3) have V2: "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e)) (\<rho>(?z \<mapsto> \<nu>\<^sub>1))" 
      by fastforce
    from 3 have "denote\<^sub>\<Lambda> e' \<rho> \<noteq> {}" by simp
    with Z have "denote\<^sub>\<Lambda> e' (\<rho>(?z \<mapsto> \<nu>\<^sub>1)) \<noteq> {}" by simp
    with 3 F V2 have "\<exists>\<nu>' \<in> denote\<^sub>\<Lambda> e' (\<rho>(?z \<mapsto> \<nu>\<^sub>1)). 
      \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e) (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>'))" by blast
    with Z obtain \<nu>' where V: "\<nu>' \<in> denote\<^sub>\<Lambda> e' \<rho> \<and> 
      \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) y e) (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>'))" by auto
    from Z have "denote\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>')) \<noteq> {}" by simp (metis val\<^sub>\<Lambda>_le_refl)
    with 3 V have "\<exists>\<nu>'' \<in> denote\<^sub>\<Lambda> (Var\<^sub>\<Lambda> ?z) (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>')). 
      \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(?z \<mapsto> \<nu>\<^sub>1, x \<mapsto> \<nu>', y \<mapsto> \<nu>''))" by (metis normal_form\<^sub>\<Lambda>.simps(2))
    with Z obtain \<nu>'' where "\<nu>'' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1 \<and> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>', y \<mapsto> \<nu>''))" by auto
    hence W: "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>', y \<mapsto> \<nu>\<^sub>1))" by auto
    from 3(4) V2' V have "\<exists>\<nu>\<^sub>2''. \<nu>' \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2' = Some \<nu>\<^sub>2'' \<and> \<nu>\<^sub>2'' \<in> denote\<^sub>\<Lambda> e' \<rho>" by auto
    then obtain \<nu>\<^sub>2'' where X: "\<nu>' \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2' = Some \<nu>\<^sub>2'' \<and> \<nu>\<^sub>2'' \<in> denote\<^sub>\<Lambda> e' \<rho>" by auto
    hence "\<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2''" by auto
    with W have Y: "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2'', y \<mapsto> \<nu>\<^sub>1))" by (metis denote\<^sub>\<Lambda>_env_monotonic2)
    from V2' have "\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2', y \<mapsto> \<nu>\<^sub>1))" by simp
    moreover from X have "\<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2''" by auto
    ultimately have "\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e (\<rho>(x \<mapsto> \<nu>\<^sub>2'', y \<mapsto> \<nu>\<^sub>1))" by auto
    with VV X Y show ?case by fastforce
  qed
  with F show ?case by (auto simp add: fun_upd_def)
next
  case (4 e' x e\<^sub>1 e\<^sub>2)
  from 4(5) obtain f \<nu>\<^sub>2 \<nu>\<^sub>2' \<nu>\<^sub>3' where F: "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>1) \<rho> \<and> 
    \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e' x e\<^sub>2) \<rho> \<and> (\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f \<and> \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" by auto
  with 4 obtain \<nu>' where V1: "\<nu>' \<in> denote\<^sub>\<Lambda> e' \<rho> \<and> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>'))" by blast
  from 4 F obtain \<nu>'' where V2: "\<nu>'' \<in> denote\<^sub>\<Lambda> e' \<rho> \<and> VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>''))" by blast
  with 4(4) V1 have "\<exists>\<nu>\<^sub>1. \<nu>' \<squnion>\<^sub>\<Lambda> \<nu>'' = Some \<nu>\<^sub>1 \<and> \<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e' \<rho>" by auto
  then obtain \<nu>\<^sub>1 where V: "\<nu>' \<squnion>\<^sub>\<Lambda> \<nu>'' = Some \<nu>\<^sub>1 \<and> \<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e' \<rho>" by auto
  hence "\<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1 \<and> \<nu>'' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>1" by auto
  with V1 V2 have "VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>\<^sub>1)) \<and> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>\<^sub>1))" by auto
  with V F have "\<exists>\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e' \<rho>. \<exists>f. VFun\<^sub>\<Lambda> f \<in> denote\<^sub>\<Lambda> e\<^sub>1 (\<rho>(x \<mapsto> \<nu>\<^sub>1)) \<and>
    (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2 (\<rho>(x \<mapsto> \<nu>\<^sub>1)). \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')" by blast
  then show ?case by (auto simp add: fun_upd_def)
qed

text \<open>And we can now prove the correctness of our operational semantics with respect to the 
denotational one: all evaluable terms have a denotation, and evaluation does not change the 
denotation of a term.\<close>

theorem eval_implies_denote [simp]: "e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow> denote\<^sub>\<Lambda> e' \<rho> \<noteq> {}"
proof (induction e e' rule: evaluate\<^sub>\<Lambda>.induct)
  case (ev_lam\<^sub>\<Lambda> x e)
  thus ?case using bot_fset.rep_eq by fastforce
qed simp_all

theorem evaluation_correctness [simp]: "e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow> denote\<^sub>\<Lambda> e \<rho> = denote\<^sub>\<Lambda> e' \<rho>"
proof (induction e e' rule: evaluate\<^sub>\<Lambda>.induct)
  case (ev_app\<^sub>\<Lambda> e\<^sub>1 x e\<^sub>1' e\<^sub>2 e\<^sub>2' e)
  have "\<And>\<nu>. (\<exists>f. (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))) \<and> 
    (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')) =
      (\<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1') \<rho>)" 
  proof
    fix \<nu>
    assume "\<exists>f. (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))) \<and> 
      (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')"
    then obtain f \<nu>\<^sub>2 \<nu>\<^sub>2' \<nu>\<^sub>3' where "(\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))) \<and> 
      \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho> \<and> (\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f \<and> \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3'" by auto
    moreover hence "\<nu>\<^sub>3' \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>2))" by auto
    ultimately show "\<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1') \<rho>" by auto
  next
    fix \<nu>
    assume "\<nu> \<in> denote\<^sub>\<Lambda> (subst\<^sub>\<Lambda> e\<^sub>2' x e\<^sub>1') \<rho>" 
    moreover from ev_app\<^sub>\<Lambda> have "denote\<^sub>\<Lambda> e\<^sub>2' \<rho> \<noteq> {} \<and> normal_form\<^sub>\<Lambda> e\<^sub>2'" by auto
    ultimately have "\<exists>\<nu>' \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<nu> \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>'))" by simp
    then obtain \<nu>' where "\<nu>' \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>'))" by auto
    hence "\<nu> \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>')) \<and> (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<nu>' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2)" 
      by simp (metis val\<^sub>\<Lambda>_le_refl)
    hence "(\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset {| (\<nu>', \<nu>) |}. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))) \<and> 
      (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset {| (\<nu>', \<nu>) |}. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')" by simp
    thus "\<exists>f. (\<forall>(\<nu>\<^sub>1, \<nu>\<^sub>2) \<in> fset f. \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>1' (\<rho>(x \<mapsto> \<nu>\<^sub>1))) \<and> 
      (\<exists>\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e\<^sub>2' \<rho>. \<exists>(\<nu>\<^sub>2', \<nu>\<^sub>3') \<in> fset f. \<nu>\<^sub>2' \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>2 \<and> \<nu> \<sqsubseteq>\<^sub>\<Lambda> \<nu>\<^sub>3')" by blast
  qed
  with ev_app\<^sub>\<Lambda> show ?case by simp
qed simp_all

text \<open>And, as promised, the fuller version of our closed-under-joins property from above. (We 
decided not to prove completeness of the evaluation relation above for space reasons; but if we 
showed that too, we could make the closed-under-joins lemma even more precise.)\<close>

lemma closed_under_joins [elim]: "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e \<rho> \<Longrightarrow> e \<Down>\<^sub>\<Lambda> e' \<Longrightarrow>
  \<exists>\<nu>. \<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e \<rho>"
proof -
  assume E: "e \<Down>\<^sub>\<Lambda> e'" 
  hence N: "normal_form\<^sub>\<Lambda> e'" by auto
  assume "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e \<rho>" and "\<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e \<rho>"
  with E have "\<nu>\<^sub>1 \<in> denote\<^sub>\<Lambda> e' \<rho> \<and> \<nu>\<^sub>2 \<in> denote\<^sub>\<Lambda> e' \<rho>" by simp
  with N obtain \<nu> where "\<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e' \<rho>" 
    using normal_forms_closed_under_joins by blast
  with E show "\<exists>\<nu>. \<nu>\<^sub>1 \<squnion>\<^sub>\<Lambda> \<nu>\<^sub>2 = Some \<nu> \<and> \<nu> \<in> denote\<^sub>\<Lambda> e \<rho>" by simp
qed

end