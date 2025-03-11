theory Isabellox_13_Interpreter
  imports Isabellox_11_Semantics
begin

text \<open>At this point we have fully-defined the semantics of Lox. And if we had just invented Lox, 
that would be well and good; but of course, Lox already exists, with an informal specification and 
reference implementation available online for anyone to peruse. It might be well here to recall 
Knuth's wise words: "Beware of bugs in the above code; I have only proved it correct, not tried it." 
(Knuth 1977, https://staff.fnwi.uva.nl/p.vanemdeboas/knuthnote.pdf) So how _can_ we match our 
semantics to reality? Formalizing the jlox interpreter (let alone the clox compiler) would be a 
heavy task; but formalizing _an_ interpreter is well within reach. Once we have an interpreter 
correct with respect to the semantics, we can extract the code and run it against the test suites 
provided with the Crafting Interpreters source. If that passes, then we have a proof that our 
semantics is, if not provably a perfect match against the jlox/clox behavioural spec*, at least 
close enough to count by the standards of the implementation list on github. So we will proceed this 
way.\<close>

text \<open>*The test suite does not nail down, for instance, whether \<open>nil(nil.x);\<close> should error on the 
inappropriate callee or the inappropriate field access in the arguments. In fact both our semantics 
and jlox evaluate the callee, then the arguments, and only then check that the callee is a function; 
but in principle our semantics could swapped the last two and the test-suite-based approach would 
have left us none the wiser.\<close>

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
  "interpret\<^sub>l NIL = INil"
| "interpret\<^sub>l (BOOLEAN b) = IBool b"
| "interpret\<^sub>l (NUMBER d) = INum d"
| "interpret\<^sub>l (STRING d) = IStr d"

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
solve this in the simplest possible way: adding a gas counter to the interpreter and decreasing it 
every evaluation step. When we finally extract this to code we will initialize the counter to 
\<open>max_int\<close> in the secure knowledge that no test program will ever exhaust that, and storage and 
operations with 2^64 are as cheap as with 1 on real hardware.\<close>

text \<open>All that said, though, the interpreter is close to a one-to-one translation of the 
denotation. \<open>Set.bind\<close> is replaced with \<open>Option.bind\<close>, and \<open>{ ... }\<close> is replaced with \<open>Some\<close>, and 
the rest mostly follows. Variable lookup is simpler, because we don't need to return a 
downwardly-closed set, but function calls are harder, because we need to evaluate the body again.\<close>

fun interpret\<^sub>e :: "nat \<Rightarrow> expr \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value\<^sub>I memory \<rightharpoonup> value\<^sub>I \<times> value\<^sub>I memory \<times> output" 
and interpret\<^sub>e\<^sub>s :: "nat \<Rightarrow> expr list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value\<^sub>I memory \<rightharpoonup> 
    value\<^sub>I list \<times> value\<^sub>I memory \<times> output" where
  "interpret\<^sub>e 0 e \<rho> \<gamma> \<sigma> = None"
| "interpret\<^sub>e (Suc g) (Literal l) \<rho> \<gamma> \<sigma> = Some (interpret\<^sub>l l, \<sigma>, empty_output)"
| "interpret\<^sub>e (Suc g) (Variable x) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> Some (lookup \<sigma> \<alpha>, \<sigma>, empty_output)
    | None \<Rightarrow> Some (fail (UndefinedVariable (id_name x), id_line x)))"
| "interpret\<^sub>e (Suc g) (Unop line op e) \<rho> \<gamma> \<sigma> = 
      Option.bind (interpret\<^sub>e g e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        case interpret\<^sub>u op line \<nu> of
          Inl \<nu>' \<Rightarrow> Some (\<nu>', \<sigma>', \<omega>)
        | Inr \<epsilon> \<Rightarrow> Some (\<omega> \<Oplus> fail \<epsilon>))"
| "interpret\<^sub>e (Suc g) (Binop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Option.bind (interpret\<^sub>e g e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Option.bind (interpret\<^sub>e g e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). 
        case interpret\<^sub>b op line \<nu>\<^sub>1 \<nu>\<^sub>2 of
          Inl \<nu> \<Rightarrow> Some (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2)
        | Inr \<epsilon> \<Rightarrow> Some (\<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> fail \<epsilon>)))"
| "interpret\<^sub>e (Suc g) (FlowBinop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Option.bind (interpret\<^sub>e g e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Option.bind (interpret\<^sub>e g e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case interpret\<^sub>f op \<nu>\<^sub>1 of
          Left \<Rightarrow> Some (\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1)
        | Right \<Rightarrow> Some (\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2)))"
| "interpret\<^sub>e (Suc g) (Assign x e) \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> Option.bind (interpret\<^sub>e g e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        Some (\<nu>, update \<sigma>' \<alpha> \<nu>, \<omega>))
    | None \<Rightarrow> Some (fail (UndefinedVariable (id_name x), id_line x)))"
| "interpret\<^sub>e (Suc g) (Call line e es) \<rho> \<gamma> \<sigma> = 
    Option.bind (interpret\<^sub>e g e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Option.bind (interpret\<^sub>e\<^sub>s g es \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case \<nu> of
          IFunc f \<alpha> \<Rightarrow> 
            if iarity f = length \<nu>s 
            then Option.bind (apply f (\<gamma>(''this'' \<mapsto> \<alpha>'), \<sigma>\<^sub>2, \<nu>s)) (\<lambda>\<Sigma>. 
              { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
            else { fail (ArityMismatch (iarity f) (length \<nu>s), line) }
        | IClass c \<alpha> \<Rightarrow> 
            let f = as_ifunction (lookup \<sigma>\<^sub>2 (the (methods c ''init'')))
            in let (\<alpha>', \<sigma>\<^sub>3) = alloc_own_addr \<sigma>\<^sub>2 (VInstance c Map.empty)
            in if arity f = length \<nu>s 
               then Set.bind (apply f (\<gamma>, \<sigma>\<^sub>3, \<nu>s)) (\<lambda>\<Sigma>. 
                  { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
               else { fail (ArityMismatch (iarity f) (length \<nu>s), line) }
        | _ \<Rightarrow> { fail (CallNotFun, line) }))"

| "interpret\<^sub>e\<^sub>s 0 [] \<rho> \<gamma> \<sigma> = None"
| "interpret\<^sub>e\<^sub>s (Suc g) [] \<rho> \<gamma> \<sigma> = Some ([], \<sigma>, empty_output)"
| "interpret\<^sub>e\<^sub>s (Suc g) (e # es) \<rho> \<gamma> \<sigma> = 
    Option.bind (interpret\<^sub>e g e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Option.bind (interpret\<^sub>e\<^sub>s g es \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        Some (\<nu> # \<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2)))"


end