
datatype token_type = 
  LEFT_PAREN | RIGHT_PAREN | LEFT_BRACE | RIGHT_BRACE | COMMA | DOT | MINUS | PLUS | SEMICOLON 
  | SLASH | STAR | BANG | BANG_EQUAL | EQUAL | EQUAL_EQUAL | GREATER | GREATER_EQUAL | LESS 
  | LESS_EQUAL | AND | CLASS | ELSE | FALSE | FUN | FOR | IF | NIL | OR | PRINT | RETURN | SUPER 
  | THIS | TRUE | VAR | WHILE 
  | IDENTIFIER of string
  | STRING of string
  | NUMBER of int
  | EOF

type token = { tok_type: token_type, tok_line: int }

datatype equality_op = EQ | NEQ
datatype comparison_op = GT | GTE | LT | LTE
datatype term_op = PLUSOP | MINUSOP
datatype factor_op = TIMES | DIV
datatype unary_op = NEG | NOT

type identifier = { id_name: string, id_line: int }

datatype expression = 
  EAssign of call option * identifier * expression
  | EOr of logic_or

and logic_or = LOAnd of logic_and * (int * logic_and) list

and logic_and = LAEq of equality * (int * equality) list

and equality = EQCompare of comparison * (int * equality_op * comparison) list

and comparison = CTerm of term * (int * comparison_op * term) list

and term = TFactor of factor * (int * term_op * factor) list

and factor = FUnary of unary * (int * factor_op * unary) list

and unary = 
  UUnary of int * unary_op * unary 
  | UCall of call

and call = CCall of primary * call_arg list

and call_arg = 
  CACall of int * arguments option
| CAField of identifier

and primary = 
  PBool of bool
  | PNil 
  | PThis of int
  | PNumber of int
  | PString of string
  | PVar of identifier
  | PParens of expression
  | PSuper of identifier

and arguments = Arguments of expression * expression list

datatype parameters = Parameters of identifier * identifier list

datatype var_decl = VDecl of identifier * expression option

datatype for_initializer = 
  FIVar of var_decl 
  | FIExpr of expression 
  | FIEmpty

datatype statement = 
  SExpr of expression
  | SFor of for_initializer * expression option * expression option * statement
  | SIf of expression * statement * statement option
  | SPrint of expression
  | SReturn of int * expression option
  | SWhile of expression * statement
  | SBlock of declaration list

and declaration = 
  DClass of identifier * identifier option * function list
  | DFun of function
  | DVar of var_decl
  | DStat of statement

and function = Function of identifier * parameters option * declaration list

datatype program = Prog of declaration list






















datatype 'a parsep = Parse of 'a * token list | ParseErr of token * string * token list | ParseFail
type 'a parse = token list -> 'a parsep

fun pure (a: 'a): 'a parse = fn ts => Parse (a, ts)
fun perr (a: token, b: string): 'a parse = fn ts => ParseErr (a, b, ts)

fun pbind (a: 'a parse) (f: 'a -> 'b parse): 'b parse = fn ts => case a ts of
      Parse (a, ts') => f a ts'
    | ParseErr (t, e, ts') => perr (t, e) ts'
    | ParseFail => ParseFail

fun por (a: 'a parse) (b: 'a parse): 'a parse = fn ts => case a ts of
      Parse (a, ts') => Parse (a, ts')
    | ParseErr (t, e, ts') => ParseErr (t, e, ts')
    | ParseFail => b ts

fun peat (t: token_type): token parse = fn ts => 
      if #tok_type (hd ts) = t then Parse (hd ts, tl ts)
      else ParseFail
   
fun peat_num (): int parse = fn ts => case #tok_type (hd ts) of
      NUMBER n => Parse (n, tl ts)
    | _ => ParseFail

fun peat_str (): string parse = fn ts => case #tok_type (hd ts) of
      STRING n => Parse (n, tl ts)
    | _ => ParseFail

fun peat_force (t: token_type, message: string): token parse = fn ts => 
      if #tok_type (hd ts) = t then Parse (hd ts, tl ts)
      else ParseErr (hd ts, message, ts)

fun peat_id (message: string): identifier parse = fn ts => case #tok_type (hd ts) of
      IDENTIFIER n => Parse ({id_name = n, id_line = #tok_line (hd ts)}, tl ts)
    | _ => ParseErr (hd ts, message, ts)

fun isGet (t: token) ([]: call_arg list): (call_arg list * identifier) parse = 
      perr (t, "Invalid assignment target.")
  | isGet t (CACall k :: args) = 
      pbind (isGet t args) (fn (args, x) => 
        pure (CACall k :: args, x))
  | isGet _ (CAField x :: []) = 
      pure ([], x)
  | isGet t (CAField x :: args) = 
      pbind (isGet t args) (fn (args, y) => 
        pure (CAField x :: args, y))

fun assign_head (_: token) (CCall(PThis line, []) : call): (call option * identifier) parse = 
      pure (NONE, { id_name = "this", id_line = line })
  | assign_head _ (CCall(PVar x, [])) = 
      pure (NONE, x)
  | assign_head t (CCall(_, [])) = 
      perr (t, "Invalid assignment target.")
  | assign_head t (CCall(p, args)) = 
      pbind (isGet t args) (fn (args, x) => 
        pure (SOME (CCall(p, args)), x))

fun getRootCall (t: token) (a: logic_or): (call option * identifier) parse = case a of
    LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UCall c, l6), l5), l4), l3), l2), l1) =>
      if l1 = [] andalso l2 = [] andalso l3 = [] andalso l4 = [] andalso l5 = [] andalso l6 = [] 
      then assign_head t c
      else perr (t, "Invalid assignment target.")
  | LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UUnary _, _), _), _), _), _), _) => 
      perr (t, "Invalid assignment target.")

fun eq_op(): (int * equality_op) parse =
  por (pbind (peat BANG_EQUAL) (fn tok => pure (#tok_line tok, NEQ)))
      (pbind (peat EQUAL_EQUAL) (fn tok => pure (#tok_line tok, EQ)))

fun cmp_op(): (int * comparison_op) parse = 
  por (pbind (peat GREATER) (fn tok => pure (#tok_line tok, GT)))
  (por (pbind (peat GREATER_EQUAL) (fn tok => pure (#tok_line tok, GTE)))
  (por (pbind (peat LESS) (fn tok => pure (#tok_line tok, LT)))
       (pbind (peat LESS_EQUAL) (fn tok => pure (#tok_line tok, LTE)))))

fun term_op(): (int * term_op) parse =
  por (pbind (peat PLUS) (fn tok => pure (#tok_line tok, PLUSOP)))
      (pbind (peat MINUS) (fn tok => pure (#tok_line tok, MINUSOP)))

fun factor_op(): (int * factor_op) parse =
  por (pbind (peat SLASH) (fn tok => pure (#tok_line tok, DIV)))
      (pbind (peat STAR) (fn tok => pure (#tok_line tok, TIMES)))

fun unary_op(): (int * unary_op) parse =
  por (pbind (peat MINUS) (fn tok => pure (#tok_line tok, NEG)))
      (pbind (peat BANG) (fn tok => pure (#tok_line tok, NOT)))

fun expression(): expression parse = 
  pbind (or()) (fn expr =>
    por 
      (pbind (peat EQUAL) (fn equals => 
      pbind (expression()) (fn value =>
      pbind (getRootCall equals expr) (fn (c, x) =>
        pure (EAssign (c, x, value)))))) 
      (pure (EOr expr)))

and or(): logic_or parse = 
  pbind (xand()) (fn expr => 
  pbind (orp()) (fn e2 => 
    pure (LOAnd(expr, e2))))

and orp(): (int * logic_and) list parse =
  por 
    (pbind (peat OR) (fn ortok =>
    pbind (xand()) (fn right =>
    pbind (orp()) (fn ands =>
      pure ((#tok_line ortok, right) :: ands)))))
    (pure [])

and xand(): logic_and parse = 
  pbind (equality()) (fn expr =>
  pbind (andp()) (fn e2 =>
    pure (LAEq(expr, e2))))

and andp(): (int * equality) list parse =
  por
    (pbind (peat AND) (fn andtok =>
    pbind (equality()) (fn right =>
    pbind (andp()) (fn e =>
      pure ((#tok_line andtok, right) :: e)))))
    (pure [])

and equality(): equality parse = 
  pbind (comparison()) (fn expr =>
  pbind (equalityp()) (fn e2 =>
    pure (EQCompare(expr, e2))))

and equalityp(): (int * equality_op * comparison) list parse =
  por 
    (pbind (eq_op()) (fn (line, opp) =>
    pbind (comparison()) (fn right =>
    pbind (equalityp()) (fn e =>
      pure ((line, opp, right) :: e)))))
    (pure [])

and comparison(): comparison parse = 
  pbind (term()) (fn expr =>
  pbind (comparisonp()) (fn e2 =>
    pure (CTerm(expr, e2))))

and comparisonp(): (int * comparison_op * term) list parse =
  por 
    (pbind (cmp_op()) (fn (line, opp) =>
    pbind (term()) (fn right =>
    pbind (comparisonp()) (fn e =>
      pure ((line, opp, right) :: e)))))
    (pure [])

and term(): term parse = 
  pbind (factor()) (fn expr =>
  pbind (termp()) (fn e2 =>
    pure (TFactor(expr, e2))))

and termp(): (int * term_op * factor) list parse =
  por
    (pbind (term_op()) (fn (line, opp) =>
    pbind (factor()) (fn right =>
    pbind (termp()) (fn e =>
      pure ((line, opp, right) :: e)))))
    (pure [])

and factor(): factor parse = 
  pbind (unary()) (fn expr =>
  pbind (factorp()) (fn e2 =>
    pure (FUnary(expr, e2))))

and factorp(): (int * factor_op * unary) list parse =
  por
    (pbind (factor_op()) (fn (line, opp) =>
    pbind (unary()) (fn u =>
    pbind (factorp()) (fn f =>
      pure ((line, opp, u) :: f)))))
    (pure [])

and unary(): unary parse =
  por
    (pbind (unary_op()) (fn (line, opp) =>
    pbind (unary()) (fn u => 
      pure (UUnary(line, opp, u)))))
    (pbind (call()) (fn c =>
      pure (UCall c)))

and call(): call parse = 
  pbind (primary()) (fn expr =>
  pbind (callp()) (fn args => 
    pure (CCall(expr, args))))

and callp(): call_arg list parse = 
  por (pbind (peat LEFT_PAREN) (fn tok1 => 
        por (pbind (peat RIGHT_PAREN) (fn tok => 
            pbind (callp()) (fn args =>
              pure (CACall(#tok_line tok, NONE) :: args))))
            (pbind (finishCallp(0, tok1)) (fn arguments =>
            pbind (peat_force (RIGHT_PAREN, "Expect ')' after arguments.")) (fn tok => 
            pbind (callp()) (fn args =>
              pure (CACall(#tok_line tok, SOME arguments) :: args)))))))
  (por (pbind (peat DOT) (fn _ => 
       pbind (peat_id "Expect property name after '.'.") (fn name => 
       pbind (callp()) (fn args =>
         pure (CAField name :: args)))))
       (pure []))

and finishCallp(size: int, tok: token): arguments parse =
  if (size >= 255) then
    perr (tok, "Can't have more than 255 arguments.")
  else 
    pbind (expression()) (fn expr =>
      por (pbind (peat COMMA) (fn tok => 
          pbind (finishCallp(size + 1, tok)) (fn (Arguments(e, es)) =>
            pure (Arguments(expr, e :: es)))))
          (pure (Arguments(expr, []))))

and primary(): primary parse =
  por (pbind (peat FALSE) (fn _ => pure (PBool false)))
  (por (pbind (peat TRUE) (fn _ => pure (PBool true)))
  (por (pbind (peat NIL) (fn _ => pure PNil))
  (por (pbind (peat THIS) (fn line => pure (PThis (#tok_line line))))
  (por (pbind (peat LEFT_PAREN) (fn _ =>
        pbind (expression()) (fn expr =>
        pbind (peat_force (RIGHT_PAREN, "Expect ')' after expression.")) (fn _ => 
            pure (PParens(expr))))))
  (por (pbind (peat SUPER) (fn _ =>  
          pbind (peat_force (DOT, "Expect '.' after 'super'.")) (fn _ => 
          pbind (peat_id ("Expect superclass method name.")) (fn name =>
            pure (PSuper name)))))
  (por (pbind (peat_num()) (fn num => pure (PNumber(num))))
  (por (pbind (peat_str()) (fn str => pure (PString(str))))
       (pbind (peat_id ("Expect expression.")) (fn name =>
          pure (PVar name))))))))))












val tokens: token list ref = ref []

exception ParseError

fun print_error(_: token, _: string) = ()

fun error(token: token, message: string): 'a = (
    print_error(token, message);
    raise ParseError
  )

val check: token_type -> bool = fn typ => #tok_type (hd (!tokens)) = typ

val consume: token_type * string -> token = (fn (typ, message) =>
  let val tok = hd (!tokens) 
  in if #tok_type tok = typ then (
      tokens := tl (!tokens);
      tok
  ) else error(tok, message)
  end)

fun synchronize(): unit =
   if #tok_type (hd (!tokens)) = SEMICOLON then (
      tokens := tl (!tokens);
      ()
   ) else if (check(EOF)) then ()
   else (
      tokens := tl (!tokens);
      case (#tok_type (hd (!tokens))) of
        CLASS => ()
        | FUN => ()
        | VAR => ()
        | FOR => ()
        | IF => ()
        | WHILE => ()
        | PRINT => ()
        | RETURN => ()
        | EOF => ()
        | _ => synchronize()
   )

fun TODO_expression(): expression = case expression()(!tokens) of 
      Parse (e, ts) => (
        tokens := ts;
        e 
      )
    | ParseErr (t, s, ts) => (
        tokens := ts;
        error(t, s) 
      )
    | ParseFail => error({tok_line = 0, tok_type = EOF}, "Should never get here") 

fun printStatement(): statement =
  let val value = TODO_expression() 
      val _ = consume(SEMICOLON, "Expect ';' after value.")
  in SPrint(value)
  end

fun expressionStatement(): statement =
  let val expr = TODO_expression()
      val _ = consume(SEMICOLON, "Expect ';' after expression.")
  in SExpr(expr)
  end

fun returnStatement(line: int): statement =
  let val value: expression option = 
            if (check(SEMICOLON)) then NONE 
            else SOME (TODO_expression())
      val _ = consume(SEMICOLON, "Expect ';' after return value.")
  in SReturn(line, value)
  end

fun parameters(size: int): parameters =
  if (size >= 255) then
      error(hd (!tokens), "Can't have more than 255 parameters.")
  else 
    let val token = case #tok_type (hd (!tokens)) of
          IDENTIFIER name => 
            let val tok = hd (!tokens)
            in (
              tokens := tl (!tokens);
              { id_name = name, id_line = #tok_line tok }
            ) end
        | _ => error(hd (!tokens), "Expect parameter name.")
    in if #tok_type (hd (!tokens)) = COMMA then (
      tokens := tl (!tokens);
      let val Parameters (p, ps) = parameters(size + 1) 
      in Parameters (token, p :: ps)
      end
    ) else Parameters(token, [])
    end

fun varDeclaration(): declaration =
  let val name = case #tok_type (hd (!tokens)) of
          IDENTIFIER name =>
            let val tok = hd (!tokens)
            in (
              tokens := tl (!tokens);
              { id_name = name, id_line = #tok_line tok }
            ) end
        | _ => error(hd (!tokens), "Expect variable name.")
      val initializer = 
            if #tok_type (hd (!tokens)) = EQUAL then (
              tokens := tl (!tokens);
              SOME (TODO_expression())
            ) else NONE
     in (
     consume(SEMICOLON, "Expect ';' after variable declaration.");
     DVar(VDecl(name, initializer))
   ) end

fun ifStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'if'.")
      val condition = (TODO_expression())
      val _ = consume(RIGHT_PAREN, "Expect ')' after if condition.")
      val thenBranch = statement()
      val elseBranch = 
            if #tok_type (hd (!tokens)) = ELSE then (
              tokens := tl (!tokens);
              SOME (statement())
            ) else NONE
  in SIf(condition, thenBranch, elseBranch)
  end

and whileStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'while'.")
      val condition = (TODO_expression())
      val _ = consume(RIGHT_PAREN, "Expect ')' after condition.")
      val body = statement()
  in SWhile(condition, body)
  end

and forStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'for'.")
      val initializer: declaration option = 
            if #tok_type (hd (!tokens)) = VAR then (
                tokens := tl (!tokens);
                SOME (varDeclaration())
            ) else if #tok_type (hd (!tokens)) = SEMICOLON then (
                tokens := tl (!tokens);
                NONE
            ) else SOME (DStat(expressionStatement()))
      val condition: expression = 
            if (check(SEMICOLON)) 
            then EOr (LOAnd (LAEq (EQCompare (CTerm (TFactor (FUnary (UCall (CCall 
              (PBool true, [])), []), []), []), []), []), []))
            else (TODO_expression())
      val _ = consume(SEMICOLON, "Expect ';' after loop condition.")
      val increment: expression option = 
            if (check(RIGHT_PAREN)) then NONE
            else SOME (TODO_expression())
      val _ = consume(RIGHT_PAREN, "Expect ')' after for clauses.")
      val body = statement()
      val body2 = case increment of
            SOME inc => SBlock([DStat(body), DStat(SExpr(inc))])
          | NONE => body
      val body3 = SWhile(condition, body2)
    in case initializer of
        SOME init => SBlock([init, DStat(body3)])
      | NONE => body3
    end

and statement(): statement =
  let val line = #tok_line (hd (!tokens))
  in case #tok_type (hd (!tokens)) of
      PRINT => (
        tokens := tl (!tokens);
        printStatement()
      )
    | LEFT_BRACE => (
        tokens := tl (!tokens);
        SBlock(block())
      )
    | IF => (
        tokens := tl (!tokens);
        ifStatement()
      )
    | WHILE => (
        tokens := tl (!tokens);
        whileStatement()
      )
    | FOR => (
        tokens := tl (!tokens);
        forStatement()
      )
    | RETURN => (
        tokens := tl (!tokens);
        returnStatement(line)
      )
    | _ => expressionStatement()
  end

and blockDecls(): declaration list =
    if (check(RIGHT_BRACE) orelse check(EOF)) then []
    else declaration() :: blockDecls()

and block(): declaration list = 
  let val statements: declaration list = blockDecls()
      val _ = consume(RIGHT_BRACE, "Expect '}' after block.")
  in statements
  end

and function(kind: string): function =
  let val name = case #tok_type (hd (!tokens)) of
            IDENTIFIER name =>
              let val tok = hd (!tokens)
              in (
                tokens := tl (!tokens);
                { id_name = name, id_line = #tok_line tok }
              ) end
          | _ => error(hd (!tokens), "Expect " ^ kind ^ " name.")
      val _ = consume(LEFT_PAREN, "Expect '(' after " ^ kind ^ " name.")
      val params: parameters option = if check(RIGHT_PAREN) then NONE else SOME (parameters(0))
      val _ = consume(RIGHT_PAREN, "Expect ')' after parameters.")
      val _ = consume(LEFT_BRACE, "Expect '{' before " ^ kind ^ " body.")
      val body = block()
  in Function(name, params, body)
  end

and methods(): function list =
  if (check(RIGHT_BRACE) orelse check(EOF)) then []
  else function("method") :: methods()

and classDeclaration(): declaration =
  let val name = case #tok_type (hd (!tokens)) of
          IDENTIFIER name =>
            let val tok = hd (!tokens)
            in (
              tokens := tl (!tokens);
              { id_name = name, id_line = #tok_line tok }
            ) end
        | _ => error(hd (!tokens), "Expect class name.")
      val superclass: identifier option = 
        if #tok_type (hd (!tokens)) = LESS then (
          tokens := tl (!tokens);
          SOME (case #tok_type (hd (!tokens)) of
            IDENTIFIER name => (
              let val tok = hd (!tokens)
              in (
                tokens := tl (!tokens);
                { id_name = name, id_line = #tok_line tok }
              ) end
            )
          | _ => error(hd (!tokens), "Expect superclass name."))
        ) else NONE
      val _ = consume(LEFT_BRACE, "Expect '{' before class body.")
      val methods: function list = methods()
      val _ = consume(RIGHT_BRACE, "Expect '}' after class body.")
  in DClass(name, superclass, methods)
  end

and declaration(): declaration = (case #tok_type (hd (!tokens)) of
      VAR => (
        tokens := tl (!tokens);
        varDeclaration()
      )
    | FUN => (
        tokens := tl (!tokens);
        DFun(function("function"))
      )
    | CLASS => (
        tokens := tl (!tokens);
        classDeclaration()
      )
    | _ => DStat(statement())) handle ParseError => (
    synchronize();
    DStat(SBlock [])
  )

fun parse(): declaration list = 
  if (check(EOF)) then [] else declaration() :: parse()
