theory AbstractSyntax
  imports Parser
begin

section \<open>Abstract Syntax\<close>

text \<open>Although defining our syntax as a close copy of the BNF from the book has clear correctness 
benefits - making it obvious when a given Isabellox \<open>program\<close> really is the same as a particular Lox 
program - it is something of a pain to work with. The amount of code required to define the two 
conceptually quite simple \<open>print\<^sub>x\<close> and \<open>ignore_lines\<^sub>x\<close> functions should be proof of that. (The 
automatic generation of the complex induction scheme required for twelve mutually-recursive 
expression types also takes Isabelle a couple of minutes, at least on the author's computer.) We 
therefore define an abstract syntax tree type that contains the same information but is easier to 
handle. The main point is to collapse the precedence-stratified expression types into a single 
\<open>expr\<close> type, with precedence indicated by tree-structure; but other minor improvements to the syntax 
will also be made. We will point these out as we pass them in the conversion (\<open>abstract\<^sub>x\<close>) 
functions.\<close>

datatype literal = NIL | BOOLEAN bool | NUMBER double | STRING string

datatype binop = 
  Plus | Minus | Times | Div 
  | GT | GTE | LT | LTE | EQ | NEQ
  | And | Or 

datatype expr = 
  Literal literal
  | Variable identifier
  | Operation nat bool expr binop expr
  | Assign identifier expr
  | Call nat expr "expr list"
  | Get nat expr identifier
  | Set expr identifier expr
  | This nat
  | Super identifier

datatype stmt =
  Expression expr
  | Print expr
  | Return nat bool expr
  | If expr stmt stmt
  | While expr stmt
  | Block "decl list"

and decl = 
  Statement stmt
  | VarDecl identifier expr
  | ClassDecl identifier "identifier option" "func list"
  | FunDecl func

and func = Function (fun_name: identifier) "identifier list" "decl list"

datatype prog = Program "decl list"

text \<open>The conversion is moderately long - we have a lot of syntax cases to go through - but mostly 
not too complicated.\<close>

text \<open>First, we simplify the operations by making a single type out of them.\<close>

primrec abstract\<^sub>e\<^sub>_\<^sub>o\<^sub>p :: "equality_op \<Rightarrow> binop" where
  "abstract\<^sub>e\<^sub>_\<^sub>o\<^sub>p equality_op.EQ = EQ"
| "abstract\<^sub>e\<^sub>_\<^sub>o\<^sub>p equality_op.NEQ = NEQ"

primrec abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p :: "comparison_op \<Rightarrow> binop" where
  "abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p comparison_op.GT = GT"
| "abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p comparison_op.GTE = GTE"
| "abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p comparison_op.LT = LT"
| "abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p comparison_op.LTE = LTE"

primrec abstract\<^sub>t\<^sub>_\<^sub>o\<^sub>p :: "term_op \<Rightarrow> binop" where
  "abstract\<^sub>t\<^sub>_\<^sub>o\<^sub>p term_op.PLUS = Plus"
| "abstract\<^sub>t\<^sub>_\<^sub>o\<^sub>p term_op.MINUS = Minus"

primrec abstract\<^sub>f\<^sub>_\<^sub>o\<^sub>p :: "factor_op \<Rightarrow> binop" where
  "abstract\<^sub>f\<^sub>_\<^sub>o\<^sub>p TIMES = Times"
| "abstract\<^sub>f\<^sub>_\<^sub>o\<^sub>p DIV = Div"

text \<open>A minor savings in syntax size: we include unary operations in our binary operations type, 
replacing \<open>-n\<close> and \<open>!b\<close> with \<open>0 - n\<close> and \<open>false = b\<close> respectively. We do keep a flag around to tell
if it used to be unary, though.\<close>

primrec abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p :: "unary_op \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr" where
  "abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p NEG line e = Operation line True (Literal (NUMBER 0\<^sub>d)) Minus e"
| "abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p NOT line e = Operation line True (Literal (BOOLEAN False)) EQ e"

text \<open>The core of the abstractor: converting all the expression types down into one. Most of it is 
just flattening - all the \<open>term\<close>, \<open>factor\<close>, etc types reducing down to calls of the \<open>Operation\<close> 
constructor, the optional nonempty \<open>arguments\<close> turning into a regular list - but it's not entirely 
automatic. In particular, notice that \<open>This\<close> looks somewhat like a variable, but \<open>Super\<close> retains a 
mandatory field access on each use.\<close>

fun abstract\<^sub>e :: "expression \<Rightarrow> expr" 
and abstract\<^sub>o :: "logic_or \<Rightarrow> expr"
and abstract\<^sub>a :: "logic_and \<Rightarrow> expr"
and abstract\<^sub>e\<^sub>q :: "equality \<Rightarrow> expr"
and abstract\<^sub>c\<^sub>m :: "comparison \<Rightarrow> expr"
and abstract\<^sub>t :: "term \<Rightarrow> expr"
and abstract\<^sub>f\<^sub>r :: "factor \<Rightarrow> expr"
and abstract\<^sub>u :: "unary \<Rightarrow> expr"
and abstract\<^sub>c :: "call \<Rightarrow> expr" 
and abstract\<^sub>c\<^sub>a :: "expr \<Rightarrow> call_arg \<Rightarrow> expr" 
and abstract\<^sub>p\<^sub>r :: "primary \<Rightarrow> expr"
and abstract\<^sub>a\<^sub>g :: "arguments \<Rightarrow> expr list" where
  "abstract\<^sub>e (EAssign (Some c) x e) = Set (abstract\<^sub>c c) x (abstract\<^sub>e e)"
| "abstract\<^sub>e (EAssign None x e) = Assign x (abstract\<^sub>e e)"
| "abstract\<^sub>e (EOr or) = abstract\<^sub>o or"

| "abstract\<^sub>o (LOAnd a as) = 
    foldl (\<lambda>e (line, a'). Operation line False e Or (abstract\<^sub>a a')) (abstract\<^sub>a a) as"

| "abstract\<^sub>a (LAEq eq eqs) = 
    foldl (\<lambda>e (line, eq'). Operation line False e And (abstract\<^sub>e\<^sub>q eq')) (abstract\<^sub>e\<^sub>q eq) eqs"

| "abstract\<^sub>e\<^sub>q (EQCompare c cs) = 
    foldl (\<lambda>e (line, op, c'). Operation line False e (abstract\<^sub>e\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>c\<^sub>m c')) 
      (abstract\<^sub>c\<^sub>m c) cs"

| "abstract\<^sub>c\<^sub>m (CTerm t ts) = 
    foldl (\<lambda>e (line, op, t'). Operation line False e (abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>t t')) 
      (abstract\<^sub>t t) ts"

| "abstract\<^sub>t (TFactor f fs) = 
    foldl (\<lambda>e (line, op, f'). Operation line False e (abstract\<^sub>t\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>f\<^sub>r f')) 
      (abstract\<^sub>f\<^sub>r f) fs"

| "abstract\<^sub>f\<^sub>r (FUnary u us) = 
    foldl (\<lambda>e (line, op, u'). Operation line False e (abstract\<^sub>f\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>u u')) 
      (abstract\<^sub>u u) us"

| "abstract\<^sub>u (UUnary line op u) = abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p op line (abstract\<^sub>u u)"
| "abstract\<^sub>u (UCall c) = abstract\<^sub>c c"

| "abstract\<^sub>c (CCall p as) = foldl abstract\<^sub>c\<^sub>a (abstract\<^sub>p\<^sub>r p) as"

| "abstract\<^sub>c\<^sub>a e (CACall line (Some as)) = Call line e (abstract\<^sub>a\<^sub>g as)"
| "abstract\<^sub>c\<^sub>a e (CACall line None) = Call line e []"
| "abstract\<^sub>c\<^sub>a e (CAField line x) = Get line e x"

| "abstract\<^sub>p\<^sub>r (PBool b) = Literal (BOOLEAN b)"
| "abstract\<^sub>p\<^sub>r PNil = Literal NIL"
| "abstract\<^sub>p\<^sub>r (PThis line) = This line"
| "abstract\<^sub>p\<^sub>r (PNumber d) = Literal (NUMBER d)"
| "abstract\<^sub>p\<^sub>r (PString s) = Literal (STRING s)"
| "abstract\<^sub>p\<^sub>r (PVar x) = Variable x"
| "abstract\<^sub>p\<^sub>r (PParens e) = abstract\<^sub>e e"
| "abstract\<^sub>p\<^sub>r (PSuper x) = Super x"

| "abstract\<^sub>a\<^sub>g (Arguments e es) = abstract\<^sub>e e # map abstract\<^sub>e es"

primrec abstract\<^sub>p\<^sub>s :: "parameters \<Rightarrow> identifier list" where
  "abstract\<^sub>p\<^sub>s (Parameters x xs) = x # xs"

text \<open>When we convert variable declarations where no initializer is present, we again take the 
opportunity to simplify by explicitly initializing them with \<open>NIL\<close>.\<close>

fun abstract\<^sub>v\<^sub>d :: "var_decl \<Rightarrow> decl" where
  "abstract\<^sub>v\<^sub>d (VDecl x (Some e)) = VarDecl x (abstract\<^sub>e e)"
| "abstract\<^sub>v\<^sub>d (VDecl x None) = VarDecl x (Literal NIL)"

text \<open>Some helpers for converting for-statements later.\<close>

primrec abstract\<^sub>f\<^sub>i :: "for_initializer \<Rightarrow> decl" where
  "abstract\<^sub>f\<^sub>i (FIVar vd) = abstract\<^sub>v\<^sub>d vd"
| "abstract\<^sub>f\<^sub>i (FIExpr e) = Statement (Expression (abstract\<^sub>e e))"
| "abstract\<^sub>f\<^sub>i FIEmpty = Statement (Block [])"

primrec abstract\<^sub>f\<^sub>t :: "expression option \<Rightarrow> expr" where
  "abstract\<^sub>f\<^sub>t (Some e) = abstract\<^sub>e e"
| "abstract\<^sub>f\<^sub>t None = Literal (BOOLEAN True)"

primrec abstract\<^sub>f\<^sub>s :: "expression option \<Rightarrow> decl" where
  "abstract\<^sub>f\<^sub>s (Some e) = Statement (Expression (abstract\<^sub>e e))"
| "abstract\<^sub>f\<^sub>s None = Statement (Block [])"

text \<open>The final step is converting statements and declarations. We get rid of for-statements 
entirely, using the equivalence 
\<open>for (init; test; step) body \<equiv> { init; while (test) { body; step } }\<close>. If the test is empty, we 
replace it with \<open>true\<close>. We similarly explicitly fill out the else cases of one-armed ifs with 
\<open>else {}\<close>, and empty returns with \<open>return nil\<close>s, but we have to keep a flag around to say if the 
return was originally empty - we'll justify this in the next section.\<close>

fun abstract\<^sub>s :: "statement \<Rightarrow> stmt" 
and abstract\<^sub>d :: "declaration \<Rightarrow> decl" 
and abstract\<^sub>f :: "function \<Rightarrow> func" where
  "abstract\<^sub>s (SExpr e) = Expression (abstract\<^sub>e e)"
| "abstract\<^sub>s (SFor fi et es s) = 
    Block [abstract\<^sub>f\<^sub>i fi,
      Statement (While (abstract\<^sub>f\<^sub>t et) (Block [Statement (abstract\<^sub>s s), abstract\<^sub>f\<^sub>s es]))]"
| "abstract\<^sub>s (SIf e st (Some sf)) = If (abstract\<^sub>e e) (abstract\<^sub>s st) (abstract\<^sub>s sf)"  
| "abstract\<^sub>s (SIf e st None) = If (abstract\<^sub>e e) (abstract\<^sub>s st) (Block [])"  
| "abstract\<^sub>s (SPrint e) = Print (abstract\<^sub>e e)"
| "abstract\<^sub>s (SReturn line (Some e)) = Return line False (abstract\<^sub>e e)"
| "abstract\<^sub>s (SReturn line None) = Return line True (Literal NIL)"
| "abstract\<^sub>s (SWhile e s) = While (abstract\<^sub>e e) (abstract\<^sub>s s)"
| "abstract\<^sub>s (SBlock ds) = Block (map abstract\<^sub>d ds)"

| "abstract\<^sub>d (DClass x s fs) = ClassDecl x s (map abstract\<^sub>f fs)"
| "abstract\<^sub>d (DFun f) = FunDecl (abstract\<^sub>f f)"
| "abstract\<^sub>d (DVar vd) = abstract\<^sub>v\<^sub>d vd"
| "abstract\<^sub>d (DStat s) = Statement (abstract\<^sub>s s)"

| "abstract\<^sub>f (function.Function x (Some ps) ds) = Function x (abstract\<^sub>p\<^sub>s ps) (map abstract\<^sub>d ds)"
| "abstract\<^sub>f (function.Function x None ds) = Function x [] (map abstract\<^sub>d ds)"

primrec abstract\<^sub>p :: "program \<Rightarrow> prog" where 
  "abstract\<^sub>p (Prog ds) = Program (map abstract\<^sub>d ds)"

end