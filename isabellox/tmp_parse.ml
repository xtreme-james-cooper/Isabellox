


fun expression(): expression parse = 
  pbind (or()) (fn expr =>
    por 
      (pbind (check\<^sub>p EQUAL) (fn equals => 
      pbind (expression()) (fn value =>
      pbind (assignment_lvalue equals expr) (fn (c, x) =>
        pure\<^sub>p (EAssign (c, x, value)))))) 
      (pure\<^sub>p (EOr expr)))

and or(): logic_or parse = 
  pbind (xand()) (fn expr => 
  pbind (orp()) (fn e2 => 
    pure\<^sub>p (LOAnd(expr, e2))))

and orp(): (int * logic_and) list parse =
  por 
    (pbind (check\<^sub>p OR) (fn ortok =>
    pbind (xand()) (fn right =>
    pbind (orp()) (fn ands =>
      pure\<^sub>p ((#tok_line ortok, right) :: ands)))))
    (pure\<^sub>p [])

and xand(): logic_and parse = 
  pbind (equality()) (fn expr =>
  pbind (andp()) (fn e2 =>
    pure\<^sub>p (LAEq(expr, e2))))

and andp(): (int * equality) list parse =
  por
    (pbind (check\<^sub>p AND) (fn andtok =>
    pbind (equality()) (fn right =>
    pbind (andp()) (fn e =>
      pure\<^sub>p ((#tok_line andtok, right) :: e)))))
    (pure\<^sub>p [])

and equality(): equality parse = 
  pbind (comparison()) (fn expr =>
  pbind (equalityp()) (fn e2 =>
    pure\<^sub>p (EQCompare(expr, e2))))

and equalityp(): (int * equality_op * comparison) list parse =
  por 
    (pbind (eq_op()) (fn (line, opp) =>
    pbind (comparison()) (fn right =>
    pbind (equalityp()) (fn e =>
      pure\<^sub>p ((line, opp, right) :: e)))))
    (pure\<^sub>p [])

and comparison(): comparison parse = 
  pbind (term()) (fn expr =>
  pbind (comparisonp()) (fn e2 =>
    pure\<^sub>p (CTerm(expr, e2))))

and comparisonp(): (int * comparison_op * term) list parse =
  por 
    (pbind (cmp_op()) (fn (line, opp) =>
    pbind (term()) (fn right =>
    pbind (comparisonp()) (fn e =>
      pure\<^sub>p ((line, opp, right) :: e)))))
    (pure\<^sub>p [])

and term(): term parse = 
  pbind (factor()) (fn expr =>
  pbind (termp()) (fn e2 =>
    pure\<^sub>p (TFactor(expr, e2))))

and termp(): (int * term_op * factor) list parse =
  por
    (pbind (term_op()) (fn (line, opp) =>
    pbind (factor()) (fn right =>
    pbind (termp()) (fn e =>
      pure\<^sub>p ((line, opp, right) :: e)))))
    (pure\<^sub>p [])

and factor(): factor parse = 
  pbind (unary()) (fn expr =>
  pbind (factorp()) (fn e2 =>
    pure\<^sub>p (FUnary(expr, e2))))

and factorp(): (int * factor_op * unary) list parse =
  por
    (pbind (factor_op()) (fn (line, opp) =>
    pbind (unary()) (fn u =>
    pbind (factorp()) (fn f =>
      pure\<^sub>p ((line, opp, u) :: f)))))
    (pure\<^sub>p [])

and unary(): unary parse =
  por
    (pbind (unary_op()) (fn (line, opp) =>
    pbind (unary()) (fn u => 
      pure\<^sub>p (UUnary(line, opp, u)))))
    (pbind (call()) (fn c =>
      pure\<^sub>p (UCall c)))

and call(): call parse = 
  pbind (primary()) (fn expr =>
  pbind (callp()) (fn args => 
    pure\<^sub>p (CCall(expr, args))))

and callp(): call_arg list parse = 
  por (pbind (check\<^sub>p LEFT_PAREN) (fn tok1 => 
        por (pbind (check\<^sub>p RIGHT_PAREN) (fn tok => 
            pbind (callp()) (fn args =>
              pure\<^sub>p (CACall(#tok_line tok, NONE) :: args))))
            (pbind (finishCallp(0, tok1)) (fn arguments =>
            pbind (check\<^sub>p_force (RIGHT_PAREN, "Expect ')' after arguments.")) (fn tok => 
            pbind (callp()) (fn args =>
              pure\<^sub>p (CACall(#tok_line tok, SOME arguments) :: args)))))))
  (por (pbind (check\<^sub>p DOT) (fn _ => 
       pbind (check\<^sub>p_id "Expect property name after '.'.") (fn name => 
       pbind (callp()) (fn args =>
         pure\<^sub>p (CAField name :: args)))))
       (pure\<^sub>p []))

and finishCallp(size: int, tok: token): arguments parse =
  if (size >= 255) then
    perr (tok, "Can't have more than 255 arguments.")
  else 
    pbind (expression()) (fn expr =>
      por (pbind (check\<^sub>p COMMA) (fn tok => 
          pbind (finishCallp(size + 1, tok)) (fn (Arguments(e, es)) =>
            pure\<^sub>p (Arguments(expr, e :: es)))))
          (pure\<^sub>p (Arguments(expr, []))))

and primary(): primary parse =
  por (pbind (check\<^sub>p FALSE) (fn _ => pure\<^sub>p (PBool false)))
  (por (pbind (check\<^sub>p TRUE) (fn _ => pure\<^sub>p (PBool true)))
  (por (pbind (check\<^sub>p NIL) (fn _ => pure\<^sub>p PNil))
  (por (pbind (check\<^sub>p THIS) (fn line => pure\<^sub>p (PThis (#tok_line line))))
  (por (pbind (check\<^sub>p LEFT_PAREN) (fn _ =>
        pbind (expression()) (fn expr =>
        pbind (check\<^sub>p_force (RIGHT_PAREN, "Expect ')' after expression.")) (fn _ => 
            pure\<^sub>p (PParens(expr))))))
  (por (pbind (check\<^sub>p SUPER) (fn _ =>  
          pbind (check\<^sub>p_force (DOT, "Expect '.' after 'super'.")) (fn _ => 
          pbind (check\<^sub>p_id ("Expect superclass method name.")) (fn name =>
            pure\<^sub>p (PSuper name)))))
  (por (pbind (check\<^sub>p_num()) (fn num => pure\<^sub>p (PNumber(num))))
  (por (pbind (check\<^sub>p_str()) (fn str => pure\<^sub>p (PString(str))))
       (pbind (check\<^sub>p_id ("Expect expression.")) (fn name =>
          pure\<^sub>p (PVar name))))))))))

fun printStatement(): statement parse =
  pbind (expression()) (fn value => 
  pbind (check\<^sub>p_force (SEMICOLON, "Expect ';' after value.")) (fn _ =>
    pure\<^sub>p (SPrint(value))))

fun expressionStatement(): statement parse =
  pbind (expression()) (fn expr => 
  pbind (check\<^sub>p_force (SEMICOLON, "Expect ';' after expression.")) (fn _ =>
    pure\<^sub>p (SExpr(expr))))

fun returnStatement(line: int): statement parse =
  pbind (por (pbind (check\<^sub>p SEMICOLON) (fn _ => 
                pure\<^sub>p NONE))
             (pbind (expression()) (fn e => 
             pbind (check\<^sub>p_force (SEMICOLON, "Expect ';' after return value.")) (fn _ =>
                pure\<^sub>p (SOME e))))) (fn value =>
  pure\<^sub>p (SReturn(line, value)))

fun parameters(size: int, tok: token): parameters parse =
  if (size >= 255) then
    perr(tok, "Can't have more than 255 parameters.")
  else 
    pbind (check\<^sub>p_id "Expect parameter name.") (fn name => 
    por (pbind (check\<^sub>p COMMA) (fn tok => 
        pbind (parameters(size + 1, tok)) (fn (Parameters (p, ps)) => 
          pure\<^sub>p (Parameters (name, p :: ps)))))
        (pure\<^sub>p (Parameters(name, []))))

fun varDeclaration(): declaration parse =
  pbind (check\<^sub>p_id "Expect variable name.") (fn name => 
  pbind (por (pbind (check\<^sub>p EQUAL) (fn _ => 
             (pbind (expression()) (fn e => 
               pure\<^sub>p (SOME e)))))
             (pure\<^sub>p NONE)) (fn initializer =>
  pbind (check\<^sub>p_force(SEMICOLON, "Expect ';' after variable declaration.")) (fn _ =>
    pure\<^sub>p (DVar(VDecl(name, initializer))))))

val true_expr = 
  EOr (LOAnd (LAEq (EQCompare (CTerm (TFactor (FUnary (UCall (CCall (PBool true, 
    [])), []), []), []), []), []), []))

fun forInitializer(): declaration option parse = 
  por (pbind (check\<^sub>p VAR) (fn _ => 
      pbind (varDeclaration()) (fn vd => 
        pure\<^sub>p (SOME vd))))
  (por (pbind (check\<^sub>p SEMICOLON) (fn _ => 
          pure\<^sub>p NONE))
       (pbind (expressionStatement()) (fn es => 
          pure\<^sub>p (SOME (DStat es)))))

fun ifStatement(): statement parse =
  pbind (check\<^sub>p_force (LEFT_PAREN, "Expect '(' after 'if'.")) (fn _ => 
  pbind (expression()) (fn condition =>
  pbind (check\<^sub>p_force (RIGHT_PAREN, "Expect ')' after if condition.")) (fn _ => 
  pbind (statement()) (fn thenBranch =>
  pbind (por (pbind (check\<^sub>p ELSE) (fn _ => 
             pbind (statement()) (fn s => 
               pure\<^sub>p (SOME s)))) 
             (pure\<^sub>p NONE)) (fn elseBranch =>
    pure\<^sub>p (SIf(condition, thenBranch, elseBranch)))))))

and whileStatement(): statement parse =
  pbind (check\<^sub>p_force(LEFT_PAREN, "Expect '(' after 'while'.")) (fn _ =>
  pbind (expression()) (fn condition =>
  pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after condition.")) (fn _ =>
  pbind (statement()) (fn body =>
    pure\<^sub>p (SWhile(condition, body))))))

and forStatement(): statement parse =
  pbind (check\<^sub>p_force(LEFT_PAREN, "Expect '(' after 'for'.")) (fn _ =>
  pbind (forInitializer()) (fn initializer => 
  pbind (por (pbind (check\<^sub>p SEMICOLON) (fn _ => 
                pure\<^sub>p true_expr)) 
             (pbind (expression()) (fn e => 
             pbind (check\<^sub>p_force(SEMICOLON, "Expect ';' after loop condition.")) (fn _ => 
               pure\<^sub>p e)))) (fn condition =>
  pbind (por (pbind (check\<^sub>p RIGHT_PAREN) (fn _ => 
                pure\<^sub>p NONE)) 
             (pbind (expression()) (fn e => 
             pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after for clauses.")) (fn _ => 
               pure\<^sub>p (SOME e))))) (fn increment =>
  pbind (statement()) (fn body =>
    let val body2 = case increment of
            SOME inc => SBlock([DStat(body), DStat(SExpr(inc))])
          | NONE => body
      val body3 = SWhile(condition, body2)
    in case initializer of
        SOME init => pure\<^sub>p (SBlock([init, DStat(body3)]))
      | NONE => pure\<^sub>p body3
    end)))))

and statement(): statement parse =
  por (pbind (check\<^sub>p PRINT) (fn _ => printStatement()))
  (por (pbind (check\<^sub>p LEFT_BRACE) (fn _ => pbind (block()) (fn ds => pure\<^sub>p (SBlock ds))))
  (por (pbind (check\<^sub>p IF) (fn _ => ifStatement()))
  (por (pbind (check\<^sub>p WHILE) (fn _ => whileStatement()))
  (por (pbind (check\<^sub>p FOR) (fn _ => forStatement()))
  (por (pbind (check\<^sub>p RETURN) (fn tok => returnStatement(#tok_line tok)))
       (expressionStatement()))))))

and blockDecls(): declaration list parse =
  pbind (pcheck RIGHT_BRACE) (fn isRB =>
  pbind (pcheck EOF) (fn isEOF => 
    if isRB orelse isEOF then pure\<^sub>p []
    else pbind (declaration()) (fn decl =>
         pbind (blockDecls()) (fn ds =>
           pure\<^sub>p (decl :: ds)))))

and block(): declaration list parse = 
  pbind (blockDecls()) (fn statements =>
  pbind (check\<^sub>p_force(RIGHT_BRACE, "Expect '}' after block.")) (fn _ =>
    pure\<^sub>p statements))

and function(kind: string): function parse =
  pbind (check\<^sub>p_id ("Expect " ^ kind ^ " name.")) (fn name =>
  pbind (check\<^sub>p_force (LEFT_PAREN, "Expect '(' after " ^ kind ^ " name.")) (fn tok =>
  pbind (por (pbind (check\<^sub>p RIGHT_PAREN) (fn _ => 
                pure\<^sub>p NONE)) 
             (pbind (parameters(0, tok)) (fn e => 
             pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after parameters.")) (fn _ => 
               pure\<^sub>p (SOME e))))) (fn params =>
  pbind (check\<^sub>p_force (LEFT_BRACE, "Expect '{' before " ^ kind ^ " body.")) (fn _ =>
  pbind (block()) (fn body => 
    pure\<^sub>p (Function(name, params, body)))))))

and methods(): function list parse =
  pbind (pcheck RIGHT_BRACE) (fn isRB =>
  pbind (pcheck EOF) (fn isEOF => 
    if isRB orelse isEOF then pure\<^sub>p []
    else pbind (function("method")) (fn m =>
         pbind (methods()) (fn ms =>
           pure\<^sub>p (m :: ms)))))

and classDeclaration(): declaration parse =
  pbind (check\<^sub>p_id("Expect class name.")) (fn name => 
  pbind (por (pbind (check\<^sub>p LESS) (fn _ => 
             pbind (check\<^sub>p_id "Expect superclass name.") (fn name => 
               pure\<^sub>p (SOME name))))
             (pure\<^sub>p NONE)) (fn superclass =>
  pbind (check\<^sub>p_force (LEFT_BRACE, "Expect '{' before class body.")) (fn _ =>
  pbind (methods()) (fn meths => 
  pbind (check\<^sub>p_force (RIGHT_BRACE, "Expect '}' after class body.")) (fn _ =>
    pure\<^sub>p (DClass(name, superclass, meths)))))))

and declaration(): declaration parse = 
  por (pbind (check\<^sub>p VAR) (fn _ => varDeclaration()))
  (por (pbind (check\<^sub>p FUN) (fn _ => pbind (function("function")) (fn fnn => pure\<^sub>p (DFun fnn))))
  (por (pbind (check\<^sub>p CLASS) (fn _ => classDeclaration()))
       (pbind (statement()) (fn s => pure\<^sub>p (DStat s)))))

fun parse(): declaration list parse = 
  pbind (pcheck RIGHT_BRACE) (fn isRB => 
    if isRB then pure\<^sub>p []
    else pbind (declaration()) (fn d =>
         pbind (parse()) (fn ds => 
           pure\<^sub>p (d :: ds))))
