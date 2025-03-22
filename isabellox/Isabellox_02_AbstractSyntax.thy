theory Isabellox_02_AbstractSyntax
  imports Isabellox_01_FloatingPoint
begin

section \<open>Abstract Syntax\<close>

text \<open>We begin the development proper with abstract syntax types for Lox. These end up looking much 
like the jlox abstract syntax types - understandably, since they're representing the same program 
trees - although we use ML-style abstract data types rather than inheritance to build them. We also
tag each identifier with a line number, so we can report errors correctly.\<close>

datatype identifier = Name (id_name: string) (id_line: nat)

datatype literal = NIL | BOOLEAN bool | NUMBER double | STRING string

datatype unop = NEG | NOT

datatype binop = 
  Plus | Minus | Times | Div 
  | GT | GTE | LT | LTE | EQ | NEQ

datatype flow_binop = And | Or 

datatype expr = 
  Literal literal
  | Variable identifier
  | Unop nat unop expr
  | Binop nat expr binop expr
  | FlowBinop nat expr flow_binop expr
  | Assign identifier expr
  | Call nat expr "expr list"
  | Get expr identifier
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
  | ClassDecl identifier "identifier option" "(identifier \<times> func) list"
  | FunDecl identifier func

and func = Function "identifier list" "decl list"

datatype prog = Program "decl list"

end