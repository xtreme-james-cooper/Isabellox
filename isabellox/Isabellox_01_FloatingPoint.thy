theory Isabellox_01_FloatingPoint
  imports Isabellox_00_Introduction
begin

section \<open>Floating Point Numbers\<close>

text \<open>First, a detail. Lox uses Java/C doubles as its single numeric type. Rather than formalize the 
IEEE 754 double-precision floating point number system directly, a task much larger than the rest of 
the specification and mostly irrelevant to its points of interest, we abstract over it. We only need 
zero and five operations on doubles anyways.\<close>

typedecl double

consts 
  double_zero :: double ("0\<^sub>d")
  double_plus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "+\<^sub>d" 50)
  double_minus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "-\<^sub>d" 50)
  double_times :: "double \<Rightarrow> double \<Rightarrow> double" (infix "*\<^sub>d" 50)
  double_div :: "double \<Rightarrow> double \<Rightarrow> double" (infix "div\<^sub>d" 50)
  double_gt :: "double \<Rightarrow> double \<Rightarrow> bool" (infix ">\<^sub>d" 50)

text \<open>While we're setting up, we'll predefine some printing/parsing functions too.\<close>

consts 
  double_to_string :: "double \<Rightarrow> string"
  string_to_double :: "string \<Rightarrow> double"

  nat_to_string :: "nat \<Rightarrow> string"

  char_is_digit :: "char \<Rightarrow> bool"
  char_is_alphanumeric :: "char \<Rightarrow> bool"
  char_is_whitespace :: "char \<Rightarrow> bool"

end