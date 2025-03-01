theory AbstractSyntax
  imports Syntax
begin

section \<open>Abstract Syntax\<close>

text \<open>Although defining our syntax as a close copy of the BNF from the book has clear correctness 
benefits - making it obvious when a given Isabellox \<open>program\<close> value really is the same as a 
particular Lox program - it is something of a pain to work with. (Generating the complex induction 
scheme required for twelve mutually-recursive expression types also takes Isabelle quite a while, at 
least on the author's computer.) We therefore define an abstract syntax tree type that contains the 
same information but is easier to handle. Amongst other things, the precedence-stratified expression 
types are flattened into a single \<open>expr\<close> type, and \<open>for\<close> loops are expanded out into while loops. We 
also regularize some types of expressions: unary operators are replaced by binary operations against 
constants, for instance, and valueless return statements now explicitly return \<open>NIL\<close>.\<close>

datatype literal = NIL | BOOLEAN bool | NUMBER int | STRING string

datatype binop = 
  Plus | Minus | Times | Div 
  | GT | GTE | LT | LTE | Eq | Neq
  | And | Or 

datatype expr = 
  Literal literal
  | Variable identifier
  | Operation nat expr binop expr
  | Assign identifier expr
  | Call nat expr "expr list"
  | Get expr identifier
  | Set expr identifier expr
  | This identifier
  | Super identifier identifier

datatype stmt =
  Expression expr
  | Print expr
  | Return nat "expr option"
  | If expr stmt stmt
  | While expr stmt
  | Block "decl list"

and decl = 
  Statement stmt
  | VarDecl identifier expr
  | Class identifier "identifier option" "func list"
  | Function func

and func = Function identifier "identifier list" "decl list"

datatype prog = Program "decl list"

end