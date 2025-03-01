theory FloatingPoint
  imports Main
begin

section \<open>Floating Point Numbers\<close>

text \<open>Rather than formalize the IEEE 754 double-precision floating point number system directly, a 
task much larger than the rest of the specification and mostly irrelevant to its points of interest, 
we abstract over it. We only need six operations on doubles anyways.\<close>

typedecl double

consts 
  double_plus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "+\<^sub>d" 50)
  double_minus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "-\<^sub>d" 50)
  double_times :: "double \<Rightarrow> double \<Rightarrow> double" (infix "*\<^sub>d" 50)
  double_div :: "double \<Rightarrow> double \<Rightarrow> double" (infix "/\<^sub>d" 50)
  double_eq :: "double \<Rightarrow> double \<Rightarrow> bool" (infix "=\<^sub>d" 50)
  double_to_string :: "double \<Rightarrow> string"

end