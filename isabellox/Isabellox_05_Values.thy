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
So the actual behavior will be much messier: a 
  \<open>(env \<times> value memory \<times> value list) \<Rightarrow> ((value \<times> value memory \<times> output) + failure)\<close> function (or 
rather, an \<open>fset\<close>). We will explain it in full when we reach the main semantics in the next 
section.\<close>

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
    (behaviour: "((env \<times> value memory \<times> value list) \<times> 
      ((value \<times> value memory \<times> output) + failure)) fset")

type_synonym func_behaviour = 
  "((env \<times> value memory \<times> value list) \<times> ((value \<times> value memory \<times> output) + failure)) fset"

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

lemma value_equals_func [simp]: "(v\<^sub>1 =\<^sub>v VFunc f\<^sub>2 \<alpha>\<^sub>2) = (\<exists>f\<^sub>1. v\<^sub>1 = VFunc f\<^sub>1 \<alpha>\<^sub>2)"
  by (induction v\<^sub>1) simp_all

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

fun find_method :: "class \<Rightarrow> string \<rightharpoonup> addr" where
  "find_method (VCClass n l c m) x = (case m x of
      Some f \<Rightarrow> Some f
    | None \<Rightarrow> Option.bind c (\<lambda>c'. find_method c' x))"

text \<open>Finally, we need calling conventions. Primitive types are passed by value; functions, classes, 
and instances are passed by-reference.\<close>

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

lemma lte_value_nil [simp]: "(VNil \<sqsubseteq>\<^sub>\<nu> v) = (v = VNil)"
  by (induction v) simp_all

lemma lte_value_bool [simp]: "(VBool b \<sqsubseteq>\<^sub>\<nu> v) = (v = VBool b)"
  by (induction v) auto

lemma lte_value_num [simp]: "(VNum d \<sqsubseteq>\<^sub>\<nu> v) = (v = VNum d)"
  by (induction v) auto

lemma lte_value_str [simp]: "(VStr s \<sqsubseteq>\<^sub>\<nu> v) = (v = VStr s)"
  by (induction v) auto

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

text \<open>We also prove some simple relations between the definedness ordering and our 
utility functions.\<close>

lemma value_equals_unique [simp]: "\<nu>\<^sub>1 \<sqsubseteq>\<^sub>\<nu> \<nu>\<^sub>1' \<Longrightarrow> (\<nu>\<^sub>1 =\<^sub>v \<nu>\<^sub>2) = (\<nu>\<^sub>1' =\<^sub>v \<nu>\<^sub>2)"
  by (induction \<nu>\<^sub>1') (simp_all split: value.splits)

lemma value_equals_unique2 [simp]: "\<nu>\<^sub>2 \<sqsubseteq>\<^sub>\<nu> \<nu>\<^sub>2' \<Longrightarrow> (\<nu>\<^sub>1 =\<^sub>v \<nu>\<^sub>2) = (\<nu>\<^sub>1 =\<^sub>v \<nu>\<^sub>2')"
  by (induction \<nu>\<^sub>2') (simp_all split: value.splits)

lemma value_to_bool_unique [simp]: "\<nu> \<sqsubseteq>\<^sub>\<nu> \<nu>' \<Longrightarrow> value_to_bool \<nu> = value_to_bool \<nu>'"
  by (induction \<nu>') (simp_all split: value.splits)

lemma update_trans [simp]: "\<sigma> \<sqsubseteq>\<^sub>\<sigma> \<sigma>' \<Longrightarrow> update \<sigma> \<alpha> \<nu>  \<sqsubseteq>\<^sub>\<sigma> update \<sigma>' \<alpha> \<nu>"
  by (induction \<sigma>, induction \<sigma>') simp_all

end