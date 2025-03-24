theory Isabellox_05_Values
  imports "HOL-Library.FSet" Isabellox_04_Memory
begin

section \<open>Values\<close>

text \<open>The sorts of values we can have are the same as the \<open>Value\<close> subclasses in jlox: nil, booleans, 
doubles, strings, functions, classes, and object instances. This makes sense, since the sorts of 
values _are_ user-visible and so should be reflected in any implementation. Primitive types are 
simple; classes have names, methods, and an optional superclass; instances have a class and fields. 
All of our reference types know their own address, so we can implement pointer equality and 
by-reference argument passing.\<close> 

text \<open>We discussed earlier how the value domain would represent functions; but in fact we need a 
little more work to fully represent them. Scott and Stratchey's lambda calculus functions were 
simply \<open>value \<Rightarrow> value\<close>s, but the behaviour of a Lox function could never be summed up in a mere 
\<open>(value \<times> value) fset\<close> or even a \<open>(value list \<times> value) fset\<close>. We need to take in and pass out a 
memory to indicate state modifications, we need to log any prints or error messages coming out of 
the body, and it will turn out that there's even a special dynamic environment we need to pass in. 
So the actual behavior will be much messier, as indicated by the actual argument type below. We will 
explain it in full when we reach the main semantics in the next section.\<close>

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
equality of functions, classes, and instances. We use the address in these sorts of values for 
pointer-equality, taking advantage of the fact that once a reference value is in our memory it may 
be updated but is is never moved or copied.\<close>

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
"simpler" of course does not mean "free". We still need to create a definedness partial order on 
values.\<close>

fun lte_value :: "value \<Rightarrow> value \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<nu>" 50) 
and lte_function :: "function \<Rightarrow> function \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>f" 50) where
  "v \<sqsubseteq>\<^sub>\<nu> VNil = (v = VNil)"
| "v \<sqsubseteq>\<^sub>\<nu> VBool b = (v = VBool b)"
| "v \<sqsubseteq>\<^sub>\<nu> VNum d = (v = VNum d)"
| "v \<sqsubseteq>\<^sub>\<nu> VStr s = (v = VStr s)"
| "v \<sqsubseteq>\<^sub>\<nu> VFunc f \<alpha> = (case v of VFunc f' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> f' \<sqsubseteq>\<^sub>f f | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>\<nu> VClass c \<alpha> = (case v of VClass c' \<alpha>' \<Rightarrow> \<alpha>' = \<alpha> \<and> c' = c | _ \<Rightarrow> False)"
| "v \<sqsubseteq>\<^sub>\<nu> VInstance c f \<alpha> = (v = VInstance c f \<alpha>)"

| "f \<sqsubseteq>\<^sub>f VFFunc n a b = (case f of VFFunc n' a' b' \<Rightarrow> n' = n \<and> a' = a \<and> fset b' \<subseteq> fset b)"

text \<open>And having defined it, we must prove it really is a partial order; that is, that it is 
reflexive, transitive, and antisymmetric. Fortunately, this proof is easy.\<close>

lemma lte_value_refl [simp]: "v \<sqsubseteq>\<^sub>\<nu> v"
and lte_function_refl [simp]: "f \<sqsubseteq>\<^sub>f f"
  by (induction v and f) (simp_all add: option.rel_sel domIff)

lemma lte_value_antisym [dest, consumes 2]: "v\<^sub>1 \<sqsubseteq>\<^sub>\<nu> v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>\<nu> v\<^sub>1 \<Longrightarrow> v\<^sub>1 = v\<^sub>2"
and lte_function_antisym [dest, consumes 2]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>1 \<Longrightarrow> f\<^sub>1 = f\<^sub>2"
  by (induction v\<^sub>1 v\<^sub>2 and f\<^sub>1 f\<^sub>2 rule: lte_value_lte_function.induct)
     (simp_all add: fset_inject split: value.splits function.splits)

lemma lte_value_trans [elim]: "v\<^sub>1 \<sqsubseteq>\<^sub>\<nu> v\<^sub>2 \<Longrightarrow> v\<^sub>2 \<sqsubseteq>\<^sub>\<nu> v\<^sub>3 \<Longrightarrow> v\<^sub>1 \<sqsubseteq>\<^sub>\<nu> v\<^sub>3"
and lte_function_trans [elim]: "f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>2 \<Longrightarrow> f\<^sub>2 \<sqsubseteq>\<^sub>f f\<^sub>3 \<Longrightarrow> f\<^sub>1 \<sqsubseteq>\<^sub>f f\<^sub>3"
  by (induction v\<^sub>2 v\<^sub>3 and f\<^sub>2 f\<^sub>3 arbitrary: v\<^sub>1 and f\<^sub>1 rule: lte_value_lte_function.induct)
     (auto split: value.splits function.splits)

text \<open>We also extend the relation over memories. Proving it is a partial order then follows 
immediately, since we already proved the properties over generically lifted memory relations last 
section.\<close>

abbreviation lte_memory :: "value memory \<Rightarrow> value memory \<Rightarrow> bool" (infix "\<sqsubseteq>\<^sub>\<sigma>" 50) where
  "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<equiv> lift_rel_memory (\<sqsubseteq>\<^sub>\<nu>) \<sigma> \<sigma>'"

lemma lte_memory_refl [simp]: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>"
  by simp

lemma lte_memory_antisym [dest, consumes 2]: "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 \<Longrightarrow> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>1 \<Longrightarrow> \<sigma>\<^sub>1 = \<sigma>\<^sub>2"
  by auto

lemma lte_memory_trans [elim]: "\<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 \<Longrightarrow> \<sigma>\<^sub>2 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3 \<Longrightarrow> \<sigma>\<^sub>1 \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>3"
  by auto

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
      list_all2 (\<sqsubseteq>\<^sub>\<nu>) \<nu>s' \<nu>s \<and> 
      ((\<gamma>, \<sigma>\<^sub>1, \<nu>s'), (\<nu>, \<sigma>\<^sub>2, \<omega>)) \<in> fset f \<and> 
      \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> \<and> 
      \<sigma>' \<sqsubseteq>\<^sub>\<sigma> \<sigma>\<^sub>2 }"

subsection \<open>States\<close>

text \<open>Our denotation will not have "states" in the conventional interpreter sense of the word, but
most of the equations will tuple up a return value with an updated memory and output. So it will be
helpful to abstract out this pattern.\<close>

type_synonym 'a state = "'a \<times> value memory \<times> output"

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
  "\<omega> \<Oplus> \<Sigma> \<equiv> (\<lambda>(\<nu>, \<sigma>, \<omega>'). (\<nu>, \<sigma>, \<omega> \<oplus> \<omega>')) ` \<Sigma>"

text \<open>We also make a generic failed state. Since, as noted, the other parts of a failed state cannot 
further affect the output, there is no need to give them meaningful values.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'a state set" where
  "fail err \<equiv> { (undefined, undefined, FailureOut '''' err) }"

text \<open>We have to extend our definedness ordering one more time, to cover program states. As with 
memories, we define a generic ordering first and instantiate it on the types we need.\<close>

fun lift_rel_state :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a state \<Rightarrow> 'a state \<Rightarrow> bool" where
  "lift_rel_state ord (\<nu>, \<sigma>, \<omega>) (\<nu>', \<sigma>', \<omega>') = (ord \<nu> \<nu>' \<and> \<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<and> \<omega> = \<omega>')"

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

text \<open>One more utility: in our denotational equations, we will often need the set of all values no 
more defined than some particular value - that is, its _downward closure_. We embed this into a full
state.\<close>

definition downward_closure :: "value \<Rightarrow> value memory \<Rightarrow> value state set" where
  "downward_closure \<nu> \<sigma> \<equiv> { (\<nu>', \<sigma>, empty_output) | \<nu>'. \<nu>' \<sqsubseteq>\<^sub>\<nu> \<nu> }"

end