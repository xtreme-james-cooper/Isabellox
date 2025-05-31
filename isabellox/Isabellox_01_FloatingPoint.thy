theory Isabellox_01_FloatingPoint
  imports Isabellox_00_Introduction
begin

section \<open>Floating Point Numbers\<close>

text \<open>First, a detail. Lox uses Java/C doubles as its single numeric type. Rather than formalize the 
IEEE 754 double-precision floating point number system directly, a task much larger than the rest of 
the specification and mostly irrelevant to its points of interest, we abstract over it. We only need 
zero and five operations on doubles anyways.\<close>

typedecl double

axiomatization 
  double_zero :: double ("0\<^sub>d") where
  double_zero_def [code]: "0\<^sub>d = undefined"

axiomatization 
  double_plus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "+\<^sub>d" 50)

axiomatization
  double_minus :: "double \<Rightarrow> double \<Rightarrow> double" (infix "-\<^sub>d" 50)

axiomatization
  double_times :: "double \<Rightarrow> double \<Rightarrow> double" (infix "*\<^sub>d" 50)

axiomatization
  double_div :: "double \<Rightarrow> double \<Rightarrow> double" (infix "div\<^sub>d" 50)

axiomatization
  double_gt :: "double \<Rightarrow> double \<Rightarrow> bool" (infix ">\<^sub>d" 50)

instantiation double :: equal
begin
definition equal_double :: "double \<Rightarrow> double \<Rightarrow> bool" where 
  "equal_double \<equiv> (=)"
instance
  by standard (simp add: equal_double_def)
end

text \<open>While we're setting up, we'll predefine some printing/parsing functions too.\<close>

axiomatization 
  double_to_string :: "double \<Rightarrow> string" where
  double_to_string_def [code]: "double_to_string d = ''''"

axiomatization
  string_to_double :: "string \<Rightarrow> double" where
  string_to_double_def [code]: "string_to_double s = 0\<^sub>d"

axiomatization
  nat_to_string :: "nat \<Rightarrow> string" where
  nat_to_string_def [code]: "nat_to_string n = ''''"

axiomatization
  char_is_digit :: "char \<Rightarrow> bool" where
  char_is_digit_def [code]: "char_is_digit ch = False"

axiomatization
  char_is_alphanumeric :: "char \<Rightarrow> bool" where
  char_is_alphanumeric_def [code]: "char_is_alphanumeric ch = False"

axiomatization
  char_is_whitespace :: "char \<Rightarrow> bool"

end