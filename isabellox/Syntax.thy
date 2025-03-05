theory Syntax
  imports Errors
begin

section \<open>Syntax\<close>

text \<open>Next, reasonably, we define the syntax of a Lox program. This follows the BNF given in 
Appendix A of the book exactly, with two exceptions. First, a few single-use productions are 
inlined, to help keep the number of mutually-recursive datatypes down. Second, names, primitive 
operators, field accesses, function calls, and return statements are all tagged with the line number 
they came from, to ensure our error messages can display it properly.\<close>

datatype identifier = Name (id_name: string) (id_line: nat)

datatype equality_op = EQ | NEQ
datatype comparison_op = GT | GTE | LT | LTE
datatype term_op = PLUS | MINUS
datatype factor_op = TIMES | DIV
datatype unary_op = NEG | NOT

datatype expression = 
  EAssign "call option" identifier expression
  | EOr logic_or

and logic_or = LOAnd logic_and "(nat \<times> logic_and) list"

and logic_and = LAEq equality "(nat \<times> equality) list"

and equality = EQCompare comparison "(nat \<times> equality_op \<times> comparison) list"

and comparison = CTerm "term" "(nat \<times> comparison_op \<times> term) list"

and "term" = TFactor factor "(nat \<times> term_op \<times> factor) list"

and factor = FUnary unary "(nat \<times> factor_op \<times> unary) list"

and unary = 
  UUnary nat unary_op unary 
  | UCall call

and call = CCall primary "call_arg list"

and call_arg = 
  CACall nat "arguments option"
| CAField nat identifier

and primary = 
  PBool bool
  | PNil 
  | PThis nat
  | PNumber double
  | PString string
  | PVar identifier
  | PParens expression
  | PSuper identifier

and arguments = Arguments expression "expression list"

datatype parameters = Parameters identifier "identifier list"

datatype var_decl = VDecl identifier "expression option"

datatype for_initializer = 
  FIVar var_decl 
  | FIExpr expression 
  | FIEmpty

datatype statement = 
  SExpr expression
  | SFor for_initializer "expression option" "expression option" statement
  | SIf expression statement "statement option"
  | SPrint expression
  | SReturn nat "expression option"
  | SWhile expression statement
  | SBlock "declaration list"

and "declaration" = 
  DClass identifier "identifier option" "function list"
  | DFun "function"
  | DVar var_decl
  | DStat statement

and "function" = Function identifier "parameters option" "declaration list"

datatype program = Prog "declaration list"

text \<open>We now define a printer that turns an Isabellox syntax tree back into a string. We make very
little effort to pretty-print, but ignoring whitespace, it is character-for-character identical to 
the original program string; we will show this in the next section.\<close>

primrec print\<^sub>i\<^sub>d :: "identifier \<Rightarrow> string" where
  "print\<^sub>i\<^sub>d (Name x _) = x"

primrec print\<^sub>e\<^sub>_\<^sub>o\<^sub>p :: "equality_op \<Rightarrow> string" where
  "print\<^sub>e\<^sub>_\<^sub>o\<^sub>p EQ = ''==''"
| "print\<^sub>e\<^sub>_\<^sub>o\<^sub>p NEQ = ''!=''"

primrec print\<^sub>c\<^sub>_\<^sub>o\<^sub>p :: "comparison_op \<Rightarrow> string" where
  "print\<^sub>c\<^sub>_\<^sub>o\<^sub>p GT = ''>''"
| "print\<^sub>c\<^sub>_\<^sub>o\<^sub>p GTE = ''>=''"
| "print\<^sub>c\<^sub>_\<^sub>o\<^sub>p LT = ''<''"
| "print\<^sub>c\<^sub>_\<^sub>o\<^sub>p LTE = ''<=''"

primrec print\<^sub>t\<^sub>_\<^sub>o\<^sub>p :: "term_op \<Rightarrow> string" where
  "print\<^sub>t\<^sub>_\<^sub>o\<^sub>p PLUS = ''+''"
| "print\<^sub>t\<^sub>_\<^sub>o\<^sub>p MINUS = ''-''"

primrec print\<^sub>f\<^sub>_\<^sub>o\<^sub>p :: "factor_op \<Rightarrow> string" where
  "print\<^sub>f\<^sub>_\<^sub>o\<^sub>p TIMES = ''*''"
| "print\<^sub>f\<^sub>_\<^sub>o\<^sub>p DIV = ''/''"

primrec print\<^sub>u\<^sub>_\<^sub>o\<^sub>p :: "unary_op \<Rightarrow> string" where
  "print\<^sub>u\<^sub>_\<^sub>o\<^sub>p NEG = ''-''"
| "print\<^sub>u\<^sub>_\<^sub>o\<^sub>p NOT = ''!''"

fun print\<^sub>e :: "expression \<Rightarrow> string" 
and print\<^sub>o :: "logic_or \<Rightarrow> string"
and print\<^sub>a :: "logic_and \<Rightarrow> string"
and print\<^sub>e\<^sub>q :: "equality \<Rightarrow> string"
and print\<^sub>c\<^sub>m :: "comparison \<Rightarrow> string"
and print\<^sub>t :: "term \<Rightarrow> string"
and print\<^sub>f\<^sub>r :: "factor \<Rightarrow> string"
and print\<^sub>u :: "unary \<Rightarrow> string"
and print\<^sub>c :: "call \<Rightarrow> string" 
and print\<^sub>c\<^sub>a :: "call_arg \<Rightarrow> string" 
and print\<^sub>p\<^sub>r :: "primary \<Rightarrow> string"
and print\<^sub>a\<^sub>g :: "arguments \<Rightarrow> string" where
  "print\<^sub>e (EAssign (Some c) x e) = print\<^sub>c c @ ''.'' @ print\<^sub>i\<^sub>d x @ '' = '' @ print\<^sub>e e"
| "print\<^sub>e (EAssign None x e) = print\<^sub>i\<^sub>d x @ '' = '' @ print\<^sub>e e"
| "print\<^sub>e (EOr or) = print\<^sub>o or"

| "print\<^sub>o (LOAnd a as) = foldl (\<lambda>s (_, a'). s @ '' or '' @ print\<^sub>a a') (print\<^sub>a a) as"

| "print\<^sub>a (LAEq e es) = foldl (\<lambda>s (_, e'). s @ '' and '' @ print\<^sub>e\<^sub>q e') (print\<^sub>e\<^sub>q e) es"

| "print\<^sub>e\<^sub>q (EQCompare c cs) = 
    foldl (\<lambda>s (_, op, c'). s @ '' '' @ print\<^sub>e\<^sub>_\<^sub>o\<^sub>p op @ '' '' @ print\<^sub>c\<^sub>m c') (print\<^sub>c\<^sub>m c) cs"

| "print\<^sub>c\<^sub>m (CTerm t ts) = 
    foldl (\<lambda>s (_, op, t'). s @ '' '' @ print\<^sub>c\<^sub>_\<^sub>o\<^sub>p op @ '' '' @ print\<^sub>t t') (print\<^sub>t t) ts"

| "print\<^sub>t (TFactor f fs) = 
    foldl (\<lambda>s (_, op, f'). s @ '' '' @ print\<^sub>t\<^sub>_\<^sub>o\<^sub>p op @ '' '' @ print\<^sub>f\<^sub>r f') (print\<^sub>f\<^sub>r f) fs"

| "print\<^sub>f\<^sub>r (FUnary u us) = 
    foldl (\<lambda>s (_, op, u'). s @ '' '' @ print\<^sub>f\<^sub>_\<^sub>o\<^sub>p op @ '' '' @ print\<^sub>u u') (print\<^sub>u u) us"

| "print\<^sub>u (UUnary _ op u) = print\<^sub>u\<^sub>_\<^sub>o\<^sub>p op @ print\<^sub>u u"
| "print\<^sub>u (UCall c) = print\<^sub>c c"

| "print\<^sub>c (CCall p as) = foldl (\<lambda>s a. s @ print\<^sub>c\<^sub>a a) (print\<^sub>p\<^sub>r p) as"

| "print\<^sub>c\<^sub>a (CACall _ (Some as)) = ''('' @ print\<^sub>a\<^sub>g as @ '')''"
| "print\<^sub>c\<^sub>a (CACall _ None) = ''()''"
| "print\<^sub>c\<^sub>a (CAField _ x) = ''.'' @ print\<^sub>i\<^sub>d x"

| "print\<^sub>p\<^sub>r (PBool True) = ''true''"
| "print\<^sub>p\<^sub>r (PBool False) = ''false''"
| "print\<^sub>p\<^sub>r PNil = ''nil''"
| "print\<^sub>p\<^sub>r (PThis _) = ''this''"
| "print\<^sub>p\<^sub>r (PNumber d) = double_to_string d"
| "print\<^sub>p\<^sub>r (PString s) = ''\"'' @ s @ ''\"''"
| "print\<^sub>p\<^sub>r (PVar x) = print\<^sub>i\<^sub>d x"
| "print\<^sub>p\<^sub>r (PParens e) = ''('' @ print\<^sub>e e @ '')''"
| "print\<^sub>p\<^sub>r (PSuper x) = ''super.'' @ print\<^sub>i\<^sub>d x"

| "print\<^sub>a\<^sub>g (Arguments e es) = foldl (\<lambda>s e'. s @ '', '' @ print\<^sub>e e') (print\<^sub>e e) es"

primrec print\<^sub>p\<^sub>s :: "parameters \<Rightarrow> string" where
  "print\<^sub>p\<^sub>s (Parameters x xs) = foldl (\<lambda>s x'. s @ '', '' @ print\<^sub>i\<^sub>d x') (print\<^sub>i\<^sub>d x) xs"

fun print\<^sub>v\<^sub>d :: "var_decl \<Rightarrow> string" where
  "print\<^sub>v\<^sub>d (VDecl x (Some e)) = ''var '' @ print\<^sub>i\<^sub>d x @ '' = '' @ print\<^sub>e e @ '';''"
| "print\<^sub>v\<^sub>d (VDecl x None) = ''var '' @ print\<^sub>i\<^sub>d x @ '';''"

primrec print\<^sub>f\<^sub>i :: "for_initializer \<Rightarrow> string" where
  "print\<^sub>f\<^sub>i (FIVar vd) = print\<^sub>v\<^sub>d vd"
| "print\<^sub>f\<^sub>i (FIExpr e) = print\<^sub>e e @ '';''"
| "print\<^sub>f\<^sub>i FIEmpty = '';''"

primrec indent :: "nat \<Rightarrow> string" where
  "indent 0 = ''''"
| "indent (Suc n) = '' '' @ indent n"

fun print\<^sub>s :: "nat \<Rightarrow> statement \<Rightarrow> string" 
and print\<^sub>d :: "nat \<Rightarrow> declaration \<Rightarrow> string" 
and print\<^sub>f :: "nat \<Rightarrow> function \<Rightarrow> string" where
  "print\<^sub>s n (SExpr e) = indent n @ print\<^sub>e e @ '';\<newline>''"
| "print\<^sub>s n (SFor fi et es s) = 
    indent n @ ''for ('' @ print\<^sub>f\<^sub>i fi @ case_option '''' print\<^sub>e et @ '';'' @ 
      case_option '''' print\<^sub>e es @ '')\<newline>'' @ print\<^sub>s (n + 2) s"
| "print\<^sub>s n (SIf e st sf) = 
    indent n @ ''if ('' @ print\<^sub>e e @ '')\<newline>'' @ print\<^sub>s (n + 2) st @ 
      case_option '''' (\<lambda>s. ''else\<newline>'' @ print\<^sub>s (n + 2) s) sf"
| "print\<^sub>s n (SPrint e) = indent n @ ''print '' @ print\<^sub>e e @ '';\<newline>''"
| "print\<^sub>s n (SReturn _ e) = indent n @ ''return '' @ case_option '''' print\<^sub>e e @ '';\<newline>''"
| "print\<^sub>s n (SWhile e s) = 
    indent n @ ''while ('' @ print\<^sub>e e @ '')\<newline>'' @ print\<^sub>s (n + 2) s"
| "print\<^sub>s n (SBlock ds) = 
    indent n @ ''{\<newline>'' @ concat (map (print\<^sub>d (n + 2)) ds) @ indent n @ ''}\<newline>''"

| "print\<^sub>d n (DClass x s fs) = 
    indent n @ ''class '' @ print\<^sub>i\<^sub>d x @ case_option '''' (\<lambda>s. '' < '' @ print\<^sub>i\<^sub>d s) s @ ''{\<newline>'' @ 
      concat (map (\<lambda>f. indent (n + 2) @ print\<^sub>f (n + 2) f) fs) @ indent n @ ''}\<newline>''"
| "print\<^sub>d n (DFun f) = indent n @ ''fun '' @ print\<^sub>f n f"
| "print\<^sub>d n (DVar vd) = indent n @ print\<^sub>v\<^sub>d vd @ ''\<newline>''"
| "print\<^sub>d n (DStat s) = print\<^sub>s n s"

| "print\<^sub>f n (Function x ps ds) = 
    print\<^sub>i\<^sub>d x @ ''('' @ case_option '''' print\<^sub>p\<^sub>s ps @ '') {\<newline>'' @ 
      concat (map (print\<^sub>d (n + 2)) ds) @ indent n @ ''}\<newline>''"

primrec print\<^sub>p :: "program \<Rightarrow> string" where 
  "print\<^sub>p (Prog ds) = concat (map (print\<^sub>d 0) ds)"

end