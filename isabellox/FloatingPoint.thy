theory FloatingPoint
  imports Main
begin

section \<open>Floating Point Numbers\<close>

text \<open>First, a detail. Lox uses Java/C doubles as its single numeric type. Rather than formalize the 
IEEE 754 double-precision floating point number system directly, a task much larger than the rest of 
the specification and mostly irrelevant to its points of interest, we abstract over it. We only need 
one constant and four operations on doubles anyways.\<close>

typedecl double

consts 
  double_zero :: double ("0\<^sub>d")
  double_plus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "+\<^sub>d" 50)
  double_minus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "-\<^sub>d" 50)
  double_times :: "double \<Rightarrow> double \<Rightarrow> double" (infix "*\<^sub>d" 50)
  double_div :: "double \<Rightarrow> double \<Rightarrow> double" (infix "/\<^sub>d" 50)

text \<open>While we're setting up, we'll predefine some printing/parsing functions too, and a few 
character constants to avoid constantly saying \<open>[CHR 10]\<close> when printing things.\<close>

consts 
   nat_to_string :: "nat \<Rightarrow> string"
   double_to_string :: "double \<Rightarrow> string"
   string_to_double :: "string \<Rightarrow> double"

definition nl :: string where "nl \<equiv> [CHR 10]" (* \n *)
definition sq :: string where "sq \<equiv> [CHR 39]" (* ' *)

end