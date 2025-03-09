theory Isabellox_04_AbstractSyntax
  imports Isabellox_01_Errors
begin

section \<open>Abstract Syntax\<close>

text \<open>Although defining our syntax as a close copy of the BNF from the book has clear correctness 
benefits - making it obvious when a given Isabellox \<open>program\<close> really is the same as a particular Lox 
program - it is something of a pain to work with. It is nonessential but would have been nice to 
have the inverse of the \<open>parsing_preserves_information\<close> theorem from the last section, for instance, 
but defining all the equivalences and well-formedness conditions would have been longer than the 
entire current \<open>Syntax\<close> theory. (Also, the automatic generation of the complex induction scheme 
required for twelve mutually-recursive expression types takes Isabelle several minutes, at least on 
the author's computer.) We therefore define an abstract syntax tree type that contains the same 
information but is easier to handle. The main point is to collapse the precedence-stratified 
expression types into a single \<open>expr\<close> type, with precedence indicated by tree-structure; but other 
minor improvements to the syntax will also be made. We will point these out as we pass them in the 
various \<open>abstract\<^sub>x\<close> functions.\<close>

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
  | ClassDecl identifier "identifier option" "(identifier \<times> func) list"
  | FunDecl identifier func

and func = Function "identifier list" "decl list"

datatype prog = Program "decl list"

end