theory Isabellox_06_SyntaxConversion
  imports Isabellox_03_Syntax Isabellox_05_AbstractSyntax
begin

subsection \<open>Syntax Conversion\<close>

text \<open>The conversion is moderately long - we have a lot of syntax cases to go through - but mostly 
not too complicated. We pull it into its own file to keep the time-consuming concrete syntax file 
out of our main compilation path.\<close>

text \<open>First, we simplify the binary operations by making a single type out of them.\<close>

primrec abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p :: "unary_op \<Rightarrow> unop" where
  "abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p unary_op.NOT = NOT"
| "abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p unary_op.NEG = NEG"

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
    foldl (\<lambda>e (line, a'). FlowBinop line e Or (abstract\<^sub>a a')) (abstract\<^sub>a a) as"

| "abstract\<^sub>a (LAEq eq eqs) = 
    foldl (\<lambda>e (line, eq'). FlowBinop line e And (abstract\<^sub>e\<^sub>q eq')) (abstract\<^sub>e\<^sub>q eq) eqs"

| "abstract\<^sub>e\<^sub>q (EQCompare c cs) = 
    foldl (\<lambda>e (line, op, c'). Binop line e (abstract\<^sub>e\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>c\<^sub>m c')) (abstract\<^sub>c\<^sub>m c) cs"

| "abstract\<^sub>c\<^sub>m (CTerm t ts) = 
    foldl (\<lambda>e (line, op, t'). Binop line e (abstract\<^sub>c\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>t t')) (abstract\<^sub>t t) ts"

| "abstract\<^sub>t (TFactor f fs) = 
    foldl (\<lambda>e (line, op, f'). Binop line e (abstract\<^sub>t\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>f\<^sub>r f')) (abstract\<^sub>f\<^sub>r f) fs"

| "abstract\<^sub>f\<^sub>r (FUnary u us) = 
    foldl (\<lambda>e (line, op, u'). Binop line e (abstract\<^sub>f\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>u u')) (abstract\<^sub>u u) us"

| "abstract\<^sub>u (UUnary line op u) = Unop line (abstract\<^sub>u\<^sub>_\<^sub>o\<^sub>p op) (abstract\<^sub>u u)"
| "abstract\<^sub>u (UCall c) = abstract\<^sub>c c"

| "abstract\<^sub>c (CCall p as) = foldl abstract\<^sub>c\<^sub>a (abstract\<^sub>p\<^sub>r p) as"

| "abstract\<^sub>c\<^sub>a e (CACall line (Some as)) = Call line e (abstract\<^sub>a\<^sub>g as)"
| "abstract\<^sub>c\<^sub>a e (CACall line None) = Call line e []"
| "abstract\<^sub>c\<^sub>a e (CAField x) = Get e x"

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

text \<open>Some helpers for converting for-statements.\<close>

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
\<open>else {}\<close>, and empty returns with \<open>return nil\<close>s, but we have to keep a flag around to say if a 
return was originally empty - we'll justify this in the next section. We also add a default 
constructor to classes: since the function list will be turned into a left-biased map, if there's 
one already defined it will safely override this default.\<close>

fun abstract\<^sub>s :: "statement \<Rightarrow> stmt" 
and abstract\<^sub>d :: "declaration \<Rightarrow> decl" 
and abstract\<^sub>f :: "function \<Rightarrow> identifier \<times> func" where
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

| "abstract\<^sub>d (DClass x s fs) = 
    ClassDecl x s (map abstract\<^sub>f fs @ [(Name ''init'' 0, Function [] [])])"
| "abstract\<^sub>d (DFun f) = (case abstract\<^sub>f f of (x, f') \<Rightarrow> FunDecl x f')"
| "abstract\<^sub>d (DVar vd) = abstract\<^sub>v\<^sub>d vd"
| "abstract\<^sub>d (DStat s) = Statement (abstract\<^sub>s s)"

| "abstract\<^sub>f (function.Function x (Some ps) ds) = (x, Function (abstract\<^sub>p\<^sub>s ps) (map abstract\<^sub>d ds))"
| "abstract\<^sub>f (function.Function x None ds) = (x, Function [] (map abstract\<^sub>d ds))"

primrec abstract\<^sub>p :: "program \<Rightarrow> prog" where 
  "abstract\<^sub>p (Prog ds) = Program (map abstract\<^sub>d ds)"

end