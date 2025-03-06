theory Values
  imports Memory "HOL-Library.FSet"
begin

section \<open>Values\<close>

text \<open>One more helper for our domain. We have defined addresses, memories, and environments, 
and are about to define values, but Lox is a real programming language that interacts with the 
outside world - at least a little - so we need an output type as well. Since a program can print 
regular output before it errors, we choose our output to be either a successful string or a pair of 
a string and a runtime error. We denote outputs by \<omega> (for Output).\<close>

datatype "output" = 
  SuccessOut (stdout: string) 
  | FailureOut (stdout: string) (stderr: "runtime_error \<times> nat")

definition empty_output :: "output" where 
  "empty_output \<equiv> SuccessOut ''''"

text \<open>We also have a function to combine output, aborting on the leftmost failure.\<close>

fun combine_output :: "output \<Rightarrow> output \<Rightarrow> output" (infixr "\<oplus>" 65) where 
  "SuccessOut s \<oplus> SuccessOut s' = SuccessOut (s @ s')"
| "SuccessOut s \<oplus> FailureOut s' err = FailureOut (s @ s') err"
| "FailureOut s err \<oplus> \<omega> = FailureOut s err"

text \<open>Now, we can define our main domain: the values the program operates on. The sorts of values we 
can have are the same as the \<open>Value\<close> subclasses in jlox: nil, booleans, doubles, strings, functions, 
classes, and object instances. This makes sense, since the sorts of values _are_ user-visible and so 
should be reflected in any implementation.\<close> 

text \<open>We would, of course, like to have the function value constructor take a \<open>value list \<Rightarrow> value\<close> 
argument* to represent the meaning of the function, but Isabelle - correctly - doesn't allow such 
inconsistent recursive types. Domain theory was invented to deal with exactly this issue, but it's 
quite complex and even then it's still its own issue to make Isabelle accept it as terminating. 
Fortunately, there's a paper from 2017 by Jeremy G. Siek ("Revisiting Elementary Denotational 
Semantics", https://arxiv.org/pdf/1707.03762; the underlying Isabelle theories are at 
https://www.isa-afp.org/entries/Decl_Sem_Fun_PL.html) on basically exactly this problem. His 
solution is to encode value-level functions as finite maps - actually, finite sets of 
domain/codomain pairs, because the Isabelle \<open>FSet\<close> library is convenient to work with - and then use 
a domain-theory-style partial order definedness over the values to ensure we can always make a 
function "more defined" if we need to. This preserves many of the nice features of denotational 
semantics - in particular, compositionality - while still being acceptable to Isabelle's termination 
checker _and_ being relatively simple to work with.\<close>

text \<open>*Actually, of course, the behaviour of a Lox function could never be summed up in a mere
\<open>value list \<Rightarrow> value\<close>; we need to take in and pass out a memory to indicate state modifications, we 
need to log any prints or error messages coming out of the body, and it will turn out that there's
even a special dynamic environment we need to pass in. So the actual behavior will be much messier, 
as indicated by the actual argument type below. We will explain it in full when we reach the main 
semantics in the next section.\<close>

datatype "value" =
  VNil
  | VBool bool
  | VNum double
  | VStr string
  | VFunc "function" addr
  | VClass "class" addr
  | VInstance "class" (fields: "string \<rightharpoonup> addr") addr
and "function" = 
  VFFunc (func_name: string) (arity: nat) 
    (behaviour: "((env \<times> value memory \<times> value list) \<times> (value \<times> value memory \<times> output)) fset")
and "class" = 
  VCClass (class_name: string) (class_line: nat) (superclass: "class option") 
    (methods: "string \<rightharpoonup> function")

text \<open>We need an equality on values. This is mostly simple, although Lox allows us to check the 
equality of functions, classes, and instances. We keep an address in these sorts of values so we can 
use pointer-equality, taking advantage of the fact that once a value is in our memory it may be 
updated but is is ever moved or copied.\<close>

primrec value_equals :: "value \<Rightarrow> value \<Rightarrow> bool" (infix "=\<^sub>v" 50) where
  "VNil =\<^sub>v v\<^sub>2 = (v\<^sub>2 = VNil)"
| "VBool b\<^sub>1 =\<^sub>v v\<^sub>2 = (v\<^sub>2 = VBool b\<^sub>1)"
| "VNum d\<^sub>1 =\<^sub>v v\<^sub>2 = (v\<^sub>2 = VNum d\<^sub>1)"
| "VStr s\<^sub>1 =\<^sub>v v\<^sub>2 = (v\<^sub>2 = VStr s\<^sub>1)"
| "VFunc _ \<alpha>\<^sub>1 =\<^sub>v v\<^sub>2 = (case v\<^sub>2 of VFunc _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"
| "VClass _ \<alpha>\<^sub>1 =\<^sub>v v\<^sub>2 = (case v\<^sub>2 of VClass _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"
| "VInstance _ _ \<alpha>\<^sub>1 =\<^sub>v v\<^sub>2 = (case v\<^sub>2 of VInstance _ _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"

text \<open>Values will also need to be be printed. Since there's no good way to print the value of a 
function, Lox (like most languages) doesn't bother to try, and our unusual representation doesn't 
become an issue.\<close>

primrec print_value :: "value \<Rightarrow> string" where
  "print_value VNil = ''nil''"
| "print_value (VBool b) = (if b then ''true'' else ''false'')"
| "print_value (VNum d) = double_to_string d"
| "print_value (VStr s) = s"
| "print_value (VFunc f _) = func_name f"
| "print_value (VClass c _) = class_name c"
| "print_value (VInstance c _ _) = class_name c @ '' instance''"

text \<open>Finally, we need a \<open>value_to_bool\<close> predicate, for boolean tests: the language considers nil 
and false to be falsy, everything else truthy.\<close>

primrec value_to_bool :: "value \<Rightarrow> bool" where
  "value_to_bool VNil = False"
| "value_to_bool (VBool b) = b"
| "value_to_bool (VNum _) = True"
| "value_to_bool (VStr _) = True"
| "value_to_bool (VFunc _ _) = True"
| "value_to_bool (VClass _ _) = True"
| "value_to_bool (VInstance _ _ _) = True"

text \<open>Siek's Elementary Denotational Semantics approach is simpler than the alternatives, but 
"simpler" of course does not mean "free". We still need to define our partial order on values.\<close>

fun lte_value :: "value \<Rightarrow> value \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>v" 50) 
and lte_function :: "function \<Rightarrow> function \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>f" 50) 
and lte_class :: "class \<Rightarrow> class \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>c" 50)  where
  "v \<sqsubseteq>\<^sub>v VNil = (v = VNil)"
| "v \<sqsubseteq>\<^sub>v VBool b = (v = VBool b)"
| "v \<sqsubseteq>\<^sub>v VNum d = (v = VNum d)"
| "v \<sqsubseteq>\<^sub>v VStr s = (v = VStr s)"
| "v \<sqsubseteq>\<^sub>v VFunc f \<alpha> = (case v of VFunc f' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> f' \<sqsubseteq>\<^sub>f f | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>v VClass c \<alpha> = (case v of VClass c' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> c' \<sqsubseteq>\<^sub>c c | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>v VInstance c f \<alpha> = (v = VInstance c f \<alpha>)"

| "f \<sqsubseteq>\<^sub>f VFFunc n a b = (case f of VFFunc n' a' b' \<Rightarrow> n' = n \<and> a' = a \<and> fset b' \<subseteq> fset b)"

| "c \<sqsubseteq>\<^sub>c VCClass n l s m = (case c of 
    VCClass n' l' s' m' \<Rightarrow> n' = n \<and> l' = l \<and> rel_option (\<sqsubseteq>\<^sub>c) s' s \<and> dom m = dom m' \<and> 
      (\<forall>x \<in> dom m. the (m' x) \<sqsubseteq>\<^sub>f the (m x)))"

text \<open>And having defined it, we must prove it really is a partial order. The only difficult cases 
are with class values, since they have the most complex structure.\<close>

lemma lte_value_refl [simp]: "v \<sqsubseteq>\<^sub>v v"
and lte_function_refl [simp]: "f \<sqsubseteq>\<^sub>f f"
and lte_class_refl [simp]: "c \<sqsubseteq>\<^sub>c c"
  by (induction v and f and c) (simp_all add: option.rel_sel domIff)

lemma lte_value_antisym [elim]: "v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>v v\<^sub>1 \<Longrightarrow> v\<^sub>1 = v\<^sub>2"
and lte_function_antisym [elim]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>1 \<Longrightarrow> f\<^sub>1 = f\<^sub>2"
and lte_class_antisym [elim]: "c\<^sub>1 \<sqsubseteq>\<^sub>c c\<^sub>2 \<Longrightarrow> c\<^sub>2 \<sqsubseteq>\<^sub>c c\<^sub>1 \<Longrightarrow> c\<^sub>1 = c\<^sub>2"
proof (induction v\<^sub>1 v\<^sub>2 and f\<^sub>1 f\<^sub>2 and c\<^sub>1 c\<^sub>2 rule: lte_value_lte_function_lte_class.induct)
  case (9 c\<^sub>1 n\<^sub>2 l\<^sub>2 s\<^sub>2 m\<^sub>2)
  then obtain s\<^sub>1 m\<^sub>1 where C1: "c\<^sub>1 = VCClass n\<^sub>2 l\<^sub>2 s\<^sub>1 m\<^sub>1 \<and> rel_option (\<sqsubseteq>\<^sub>c) s\<^sub>1 s\<^sub>2 \<and> dom m\<^sub>2 = dom m\<^sub>1 \<and> 
    (\<forall>x \<in> dom m\<^sub>2. the (m\<^sub>2 x) \<sqsubseteq>\<^sub>f the (m\<^sub>1 x))" by (simp split: class.splits) fastforce
  from 9 C1 have S: "\<And>a b. a \<in> set_option s\<^sub>1 \<Longrightarrow> b \<in> set_option s\<^sub>2 \<Longrightarrow> a \<sqsubseteq>\<^sub>c b \<Longrightarrow> b \<sqsubseteq>\<^sub>c a \<Longrightarrow> a = b" 
    by simp
  from 9 C1 have "rel_option (\<sqsubseteq>\<^sub>c) s\<^sub>2 s\<^sub>1" by simp
  with C1 S have A: "s\<^sub>1 = s\<^sub>2" by (cases s\<^sub>1, simp, cases s\<^sub>2) simp_all
  have "m\<^sub>1 = m\<^sub>2" 
  proof 
    fix x
    from C1 show "m\<^sub>1 x = m\<^sub>2 x" 
    proof (cases "x \<in> dom m\<^sub>1")
      case True
      then obtain f\<^sub>1 where F1: "m\<^sub>1 x = Some f\<^sub>1" by auto
      from C1 True obtain f\<^sub>2 where "m\<^sub>2 x = Some f\<^sub>2" by auto
      with 9 C1 True F1 show ?thesis by fastforce
    qed auto
  qed
  with C1 A show ?case by simp
qed (simp_all add: fset_inject split: value.splits function.splits)

lemma lte_value_trans [elim]: "v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>v v\<^sub>3 \<Longrightarrow> v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>3"
and lte_function_trans [elim]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>3 \<Longrightarrow> f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>3"
and lte_class_trans [elim]: "c\<^sub>1 \<sqsubseteq>\<^sub>c c\<^sub>2 \<Longrightarrow> c\<^sub>2 \<sqsubseteq>\<^sub>c c\<^sub>3 \<Longrightarrow> c\<^sub>1 \<sqsubseteq>\<^sub>c c\<^sub>3"
proof (induction v\<^sub>2 v\<^sub>3 and f\<^sub>2 f\<^sub>3 and c\<^sub>2 c\<^sub>3 arbitrary: v\<^sub>1 and f\<^sub>1 and c\<^sub>1 
      rule: lte_value_lte_function_lte_class.induct)
  case (9 c\<^sub>2 n\<^sub>3 l\<^sub>3 s\<^sub>3 m\<^sub>3)
  then obtain s\<^sub>2 m\<^sub>2 where C2: "c\<^sub>2 = VCClass n\<^sub>3 l\<^sub>3 s\<^sub>2 m\<^sub>2 \<and> rel_option (\<sqsubseteq>\<^sub>c) s\<^sub>2 s\<^sub>3 \<and> dom m\<^sub>3 = dom m\<^sub>2 \<and> 
    (\<forall>x \<in> dom m\<^sub>3. the (m\<^sub>2 x) \<sqsubseteq>\<^sub>f the (m\<^sub>3 x))" by (simp split: class.splits) fastforce
  with 9 obtain s\<^sub>1 m\<^sub>1 where C1: "c\<^sub>1 = VCClass n\<^sub>3 l\<^sub>3 s\<^sub>1 m\<^sub>1 \<and> rel_option (\<sqsubseteq>\<^sub>c) s\<^sub>1 s\<^sub>2 \<and> dom m\<^sub>2 = dom m\<^sub>1 \<and> 
    (\<forall>x \<in> dom m\<^sub>3. the (m\<^sub>1 x) \<sqsubseteq>\<^sub>f the (m\<^sub>2 x))" by (simp split: class.splits) fastforce
  from 9(1) C2 C1 have "rel_option (\<sqsubseteq>\<^sub>c) s\<^sub>1 s\<^sub>3" 
    by (cases s\<^sub>1, simp) (cases s\<^sub>2, simp, cases s\<^sub>3, fastforce+)
  with 9 C2 C1 show ?case by simp
qed (auto split: value.splits function.splits)

text \<open>Having the partial order on values enables us to define a partial order on memories. (It might 
be more direct to use the memory abstraction's internals to define it, but the below properties of
\<open>valid_pointer\<close> and \<open>lookup\<close> are what we will actually need anyways.)\<close>

definition lte_memory :: "value memory \<Rightarrow> value memory \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<sigma>" 50) where
  "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<equiv> 
    (\<forall>\<alpha>. valid_pointer \<sigma> \<alpha> = valid_pointer \<sigma>' \<alpha> \<and> 
      (valid_pointer \<sigma> \<alpha> \<longrightarrow> lookup \<sigma> \<alpha> \<sqsubseteq>\<^sub>v lookup \<sigma>' \<alpha>))"

text \<open>And now we can define function application, which will be useful in the full semantics. It's 
a bit messy, thanks to the complexity of the function domain, but the basic idea is: collect all the 
states matching the output of the function when applied to all the states matching the input of the 
function, where "matching" means at least as defined on the domain and at most as defined on the 
codomain. (This is covered in more detail in Siek's paper.)\<close>

fun "apply" :: "function \<Rightarrow> (env \<times> value memory \<times> value list) \<Rightarrow> 
    (value \<times> value memory \<times> output) set" where
  "apply (VFFunc x a f) (\<gamma>, \<sigma>, \<nu>s) = 
    { (\<nu>', \<sigma>', \<omega>) | \<nu>' \<sigma>' \<omega>. \<exists>\<sigma>\<^sub>1 \<nu>s' \<nu> \<sigma>\<^sub>2. 
      \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> list_all2 (\<sqsubseteq>\<^sub>v) \<nu>s' \<nu>s \<and> 
      ((\<gamma>, \<sigma>\<^sub>1, \<nu>s'), (\<nu>, \<sigma>\<^sub>2, \<omega>)) \<in> fset f \<and> 
      \<nu>' \<sqsubseteq>\<^sub>v \<nu> \<and> \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 }"

end