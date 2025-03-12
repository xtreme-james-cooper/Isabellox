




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
