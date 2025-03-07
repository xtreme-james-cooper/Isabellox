theory Values
  imports Memory "HOL-Library.FSet"
begin

section \<open>Values\<close>

text \<open>One more helper for our domain. We have defined addresses, memories, and environments, 
and are about to define values, but Lox is a real programming language that interacts with the 
outside world - at least a little - so we need an output type as well. Since a program can print 
regular output before it errors, we choose our output to be either a successful string or a pair of 
a string and a runtime error.\<close>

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

datatype "class" = 
  VCClass (class_name: string) (class_line: nat) (superclass: "class option") 
    (methods: "string \<rightharpoonup> addr")

datatype "value" =
  VNil
  | VBool bool
  | VNum double
  | VStr string
  | VFunc (as_function: "function") addr
  | VClass (as_class: "class") addr
  | VInstance "class" (fields: "string \<rightharpoonup> addr") addr
and "function" = 
  VFFunc (func_name: string) (arity: nat) 
    (behaviour: "((env \<times> value memory \<times> value list) \<times> (value \<times> value memory \<times> output)) fset")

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

text \<open>Values will also need to be be printed. Since there's no good way to print a function, Lox 
(like most languages) doesn't bother to try, and our unusual representation doesn't become an 
issue.\<close>

primrec value_to_string :: "value \<Rightarrow> string" where
  "value_to_string VNil = ''nil''"
| "value_to_string (VBool b) = (if b then ''true'' else ''false'')"
| "value_to_string (VNum d) = double_to_string d"
| "value_to_string (VStr s) = s"
| "value_to_string (VFunc f _) = func_name f"
| "value_to_string (VClass c _) = class_name c"
| "value_to_string (VInstance c _ _) = class_name c @ '' instance''"

text \<open>We need a \<open>value_to_bool\<close> predicate, for boolean tests: the language considers nil and false 
to be falsy, everything else truthy.\<close>

primrec value_to_bool :: "value \<Rightarrow> bool" where
  "value_to_bool VNil = False"
| "value_to_bool (VBool b) = b"
| "value_to_bool (VNum _) = True"
| "value_to_bool (VStr _) = True"
| "value_to_bool (VFunc _ _) = True"
| "value_to_bool (VClass _ _) = True"
| "value_to_bool (VInstance _ _ _) = True"

text \<open>When looking up methods, we need to recurse through the superclasses until we find it.\<close>

fun find_method :: "string \<Rightarrow> class \<rightharpoonup> addr" where
  "find_method x (VCClass n l c m) = (case m x of
      Some f \<Rightarrow> Some f
    | None \<Rightarrow> Option.bind c (find_method x))"

text \<open>Finally, we need calling conventions. Functions, classes, and instances are passed 
by-reference; primitive types are passed by value.\<close>

datatype calling_convention = ByValue | ByReference addr

primrec value_cc :: "value \<Rightarrow> calling_convention" where
  "value_cc VNil = ByValue"
| "value_cc (VBool b) = ByValue"
| "value_cc (VNum _) = ByValue"
| "value_cc (VStr _) = ByValue"
| "value_cc (VFunc _ \<alpha>) = ByReference \<alpha>"
| "value_cc (VClass _ \<alpha>) = ByReference \<alpha>"
| "value_cc (VInstance _ _ \<alpha>) = ByReference \<alpha>"

text \<open>Siek's Elementary Denotational Semantics approach is simpler than the alternatives, but 
"simpler" of course does not mean "free". We still need to define our definedness partial order on 
values.\<close>

fun lte_value :: "value \<Rightarrow> value \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>v" 50) 
and lte_function :: "function \<Rightarrow> function \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>f" 50) where
  "v \<sqsubseteq>\<^sub>v VNil = (v = VNil)"
| "v \<sqsubseteq>\<^sub>v VBool b = (v = VBool b)"
| "v \<sqsubseteq>\<^sub>v VNum d = (v = VNum d)"
| "v \<sqsubseteq>\<^sub>v VStr s = (v = VStr s)"
| "v \<sqsubseteq>\<^sub>v VFunc f \<alpha> = (case v of VFunc f' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> f' \<sqsubseteq>\<^sub>f f | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>v VClass c \<alpha> = (case v of VClass c' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> c' = c | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>v VInstance c f \<alpha> = (v = VInstance c f \<alpha>)"

| "f \<sqsubseteq>\<^sub>f VFFunc n a b = (case f of VFFunc n' a' b' \<Rightarrow> n' = n \<and> a' = a \<and> fset b' \<subseteq> fset b)"

text \<open>And having defined it, we must prove it really is a partial order. Fortunately, this proof is 
easy.\<close>

lemma lte_value_refl [simp]: "v \<sqsubseteq>\<^sub>v v"
and lte_function_refl [simp]: "f \<sqsubseteq>\<^sub>f f"
  by (induction v and f) (simp_all add: option.rel_sel domIff)

lemma lte_value_antisym [dest, consumes 2]: "v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>v v\<^sub>1 \<Longrightarrow> v\<^sub>1 = v\<^sub>2"
and lte_function_antisym [dest, consumes 2]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>1 \<Longrightarrow> f\<^sub>1 = f\<^sub>2"
  by (induction v\<^sub>1 v\<^sub>2 and f\<^sub>1 f\<^sub>2 rule: lte_value_lte_function.induct)
     (simp_all add: fset_inject split: value.splits function.splits)

lemma lte_value_trans [elim]: "v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>v v\<^sub>3 \<Longrightarrow> v\<^sub>1 \<sqsubseteq>\<^sub>v v\<^sub>3"
and lte_function_trans [elim]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>3 \<Longrightarrow> f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>3"
  by (induction v\<^sub>2 v\<^sub>3 and f\<^sub>2 f\<^sub>3 arbitrary: v\<^sub>1 and f\<^sub>1 rule: lte_value_lte_function.induct)
     (auto split: value.splits function.splits)

text \<open>We also extend it over memories. Proving it is a partial order then follows.\<close>

abbreviation lte_memory :: "value memory \<Rightarrow> value memory \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<sigma>" 50) where
  "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<equiv> lift_rel_memory (\<sqsubseteq>\<^sub>v) \<sigma> \<sigma>'"

lemma lte_memory_refl [simp]: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>"
  by (induction \<sigma>) (simp_all split: sum.splits)

lemma lte_memory_antisym [dest, consumes 2]: "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 \<Longrightarrow> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1 \<Longrightarrow> \<sigma>\<^sub>1 = \<sigma>\<^sub>2"
  by (induction \<sigma>\<^sub>1, cases \<sigma>\<^sub>2) (auto split: sum.splits)

lemma lte_memory_trans [elim]: "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 \<Longrightarrow> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<Longrightarrow> \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3"
  by (induction \<sigma>\<^sub>1, cases \<sigma>\<^sub>2, cases \<sigma>\<^sub>3) (simp_all split: sum.splits)

text \<open>And now we can define function application, which will be useful in the full semantics. It's 
a bit messy, thanks to the complexity of the function domain, but the basic idea is: collect all the 
states matching the output of the function when applied to all the states matching the input of the 
function, where "matching" means at least as defined on the input and at _most_ as defined on the 
output. In this way, we can ensure that we don't "create information", but also aren't unduly 
restricted by an underdefined value. (This is covered in more detail in Siek's paper.)\<close>

fun "apply" :: "function \<Rightarrow> (env \<times> value memory \<times> value list) \<Rightarrow> 
    (value \<times> value memory \<times> output) set" where
  "apply (VFFunc x a f) (\<gamma>, \<sigma>, \<nu>s) = 
    { (\<nu>', \<sigma>', \<omega>) | \<nu>' \<sigma>' \<omega> \<sigma>\<^sub>1 \<nu>s' \<nu> \<sigma>\<^sub>2. 
      \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma> \<and> 
      list_all2 (\<sqsubseteq>\<^sub>v) \<nu>s' \<nu>s \<and> 
      ((\<gamma>, \<sigma>\<^sub>1, \<nu>s'), (\<nu>, \<sigma>\<^sub>2, \<omega>)) \<in> fset f \<and> 
      \<nu>' \<sqsubseteq>\<^sub>v \<nu> \<and> 
      \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 }"

end