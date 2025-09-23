theory Isabellox_10_Interpreter
  imports Isabellox_09_Resolver
begin

section \<open>Interpreter\<close>

text \<open>Our interpeter needs its own form of value, since we cannot manipulate infinite sets directly 
in OCaml. But aside from having our functions carry around their code bodies instead of an abstract 
behaviour, the rest of the value sorts can remain the same.\<close>

datatype function\<^sub>I = 
  IFFunc (ifunc_name: string) (iarity: nat) (ibody: "decl list")

datatype class\<^sub>I = 
  VCClass (iclass_name: string) (iclass_line: nat) (isuperclass: "class\<^sub>I option") 
    (imethods: "string \<rightharpoonup> function\<^sub>I")

datatype value\<^sub>I =
  INil
  | IBool bool
  | INum double
  | IStr string
  | IFunc (as_ifunction: function\<^sub>I) addr
  | IClass class\<^sub>I addr
  | IInstance class\<^sub>I (ifields: "string \<rightharpoonup> addr") addr

primrec value\<^sub>I_equals :: "value\<^sub>I \<Rightarrow> value\<^sub>I \<Rightarrow> bool" (infix "=\<^sub>I" 50) where
  "INil =\<^sub>I v\<^sub>2 = (v\<^sub>2 = INil)"
| "IBool b\<^sub>1 =\<^sub>I v\<^sub>2 = (v\<^sub>2 = IBool b\<^sub>1)"
| "INum d\<^sub>1 =\<^sub>I v\<^sub>2 = (v\<^sub>2 = INum d\<^sub>1)"
| "IStr s\<^sub>1 =\<^sub>I v\<^sub>2 = (v\<^sub>2 = IStr s\<^sub>1)"
| "IFunc _ \<alpha>\<^sub>1 =\<^sub>I v\<^sub>2 = (case v\<^sub>2 of IFunc _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"
| "IClass _ \<alpha>\<^sub>1 =\<^sub>I v\<^sub>2 = (case v\<^sub>2 of IClass _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"
| "IInstance _ _ \<alpha>\<^sub>1 =\<^sub>I v\<^sub>2 = (case v\<^sub>2 of IInstance _ _ \<alpha>\<^sub>2 \<Rightarrow> \<alpha>\<^sub>1 = \<alpha>\<^sub>2 | _ \<Rightarrow> False)"

primrec value\<^sub>I_to_bool :: "value\<^sub>I \<Rightarrow> bool" where
  "value\<^sub>I_to_bool INil = False"
| "value\<^sub>I_to_bool (IBool b) = b"
| "value\<^sub>I_to_bool (INum _) = True"
| "value\<^sub>I_to_bool (IStr _) = True"
| "value\<^sub>I_to_bool (IFunc _ _) = True"
| "value\<^sub>I_to_bool (IClass _ _) = True"
| "value\<^sub>I_to_bool (IInstance _ _ _) = True"

text \<open>The errors and outputs also remain the same, of course, and \<open>memory\<close> conveniently is already 
abstracted over the stored value type, so we can proceed immediately to the interpreter. Operations, 
except for the different type of values, are identical.\<close>

primrec interpret\<^sub>l :: "literal \<Rightarrow> value\<^sub>I" where
  "interpret\<^sub>l LNIL = INil"
| "interpret\<^sub>l (LBOOL b) = IBool b"
| "interpret\<^sub>l (LNUM d) = INum d"
| "interpret\<^sub>l (LSTR d) = IStr d"

primrec interpret\<^sub>u :: "unop \<Rightarrow> nat \<Rightarrow> value\<^sub>I \<Rightarrow> value\<^sub>I + runtime_error \<times> nat" where
  "interpret\<^sub>u NEG line v = (case v of
      INum n \<Rightarrow> Inl (INum (0\<^sub>d -\<^sub>d n))
    | _ \<Rightarrow> Inr (BadNumberArg, line))"
| "interpret\<^sub>u NOT line v = Inl (IBool (\<not> value\<^sub>I_to_bool v))"

primrec interpret\<^sub>b :: "binop \<Rightarrow> nat \<Rightarrow> value\<^sub>I \<Rightarrow> value\<^sub>I \<Rightarrow> value\<^sub>I + runtime_error \<times> nat" where
  "interpret\<^sub>b Plus line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (INum (n +\<^sub>d m))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | IStr s \<Rightarrow> (case l of
        IStr t \<Rightarrow> Inl (IStr (s @ t))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | _ \<Rightarrow> Inr (BadAddArgs, line))"
| "interpret\<^sub>b Minus line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (INum (n -\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b Times line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (INum (n *\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b Div line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (INum (n div\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b GT line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (IBool (n >\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b GTE line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (IBool (n >\<^sub>d m \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b LT line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (IBool (m >\<^sub>d n))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b LTE line l r = (case l of
      INum n \<Rightarrow> (case l of
        INum m \<Rightarrow> Inl (IBool (m >\<^sub>d n \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "interpret\<^sub>b EQ line l r = Inl (IBool (l =\<^sub>I r))"
| "interpret\<^sub>b NEQ line l r = Inl (IBool (\<not>(l =\<^sub>I r)))"

primrec interpret\<^sub>f :: "flow_binop \<Rightarrow> value\<^sub>I \<Rightarrow> side" where
  "interpret\<^sub>f And l = (if value\<^sub>I_to_bool l then Right else Left)"
| "interpret\<^sub>f Or l = (if value\<^sub>I_to_bool l then Left else Right)"

text \<open>Just as with the semantics, things get rougher immediately upon reaching expressions. In fact 
things are even worse with the interpreter, because a call to a function in the interpreter must
interpret the body stored in the value each time; so not only must \<open>interpret\<^sub>e\<close> mutually recurse 
with \<open>interpret\<^sub>s\<close> and \<open>interpret\<^sub>d\<close>, but none of them can any longer be guaranteed to terminate. We 
solve this in the same way as the parser: adding a gas counter and decreasing it every evaluation 
step. When we finally extract this to code we will initialize the counter to \<open>max_int\<close> in the secure 
knowledge that no test program will ever exhaust that, and that on real hardware, storage and 
operations at 2^64 are as cheap as at 1.\<close>

text \<open>All that said, though, the interpreter is close to a one-to-one translation of the 
denotation. \<open>Set.bind\<close> is replaced with \<open>Option.bind\<close>, and \<open>{ ... }\<close> is replaced with \<open>Some\<close>, and 
the rest mostly follows. Variable lookup is simpler, because we don't need to return a 
downwardly-closed set, but function calls are harder, because we need to evaluate the body again.\<close>

definition interpret\<^sub>p :: "nat \<Rightarrow> prog \<rightharpoonup> string + failure" where
  "interpret\<^sub>p k p \<equiv> undefined"

text \<open>Unlike the parser, where we successfully bounded the amount of work done, the interpreter 
cannot be made terminating without losing some possible computations. We therefor break up our 
correctness proof into two cases: if the program terminates, then there is _some_ amount of gas that
will see the interpreter complete its evaluation; and if the program does not terminate, then no 
amount of gas will suffice.\<close>

lemma interpreter_single_outcome [dest]: "interpret\<^sub>p k p = Some \<omega> \<Longrightarrow> interpret\<^sub>p m p = Some \<omega>' \<Longrightarrow> 
    \<omega> = \<omega>'"
  by simp

lemma interpreter_correct_success [simp]: "\<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>} \<Longrightarrow> \<exists>k. interpret\<^sub>p k p = Some \<omega>"
  by simp

lemma interpreter_correct_nontermination [simp]: "\<lbrakk> p \<rbrakk>\<^sub>p = {} \<Longrightarrow> interpret\<^sub>p k p = None"
  by simp

text \<open>This allows us to prove the overall correctness of the interpreter: if it gets any answer at 
all, it got the correct answer.\<close>

theorem interpreter_correct [dest]: "interpret\<^sub>p k p = Some \<omega> \<Longrightarrow> \<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>}"
proof (cases "\<lbrakk> p \<rbrakk>\<^sub>p = {}")
  case True
  hence "interpret\<^sub>p k p = None" by simp
  moreover assume "interpret\<^sub>p k p = Some \<omega>" 
  ultimately show "\<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>}" by simp
next
  case False
  then obtain \<omega>' where "\<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>'}" by force
  moreover then obtain k' where "interpret\<^sub>p k' p = Some \<omega>'" by fastforce 
  moreover assume "interpret\<^sub>p k p = Some \<omega>" 
  ultimately show "\<lbrakk> p \<rbrakk>\<^sub>p = {\<omega>}" by auto
qed

end