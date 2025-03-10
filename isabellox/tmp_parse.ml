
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

;;;





















val tokens: token list ref = ref []

exception ParseError

fun print_error(_: token, _: string) = ()

fun error(token: token, message: string): 'a = (
    print_error(token, message);
    raise ParseError
  )

fun check(typ: token_type): bool = #tok_type (hd (!tokens)) = typ

fun match(typ: token_type): bool =
  if #tok_type (hd (!tokens)) = typ then (
      tokens := tl (!tokens);
      true
  ) else false

fun matchNUM(): int option = case #tok_type (hd (!tokens)) of
      NUMBER num => (
        tokens := tl (!tokens);
        SOME num
      ) 
    | _ => NONE

fun matchSTR(): string option = case #tok_type (hd (!tokens)) of
      STRING str => (
        tokens := tl (!tokens);
        SOME str
      ) 
    | _ => NONE

fun matchID(): identifier option = case #tok_type (hd (!tokens)) of
      IDENTIFIER id =>
        let val line = #tok_line (hd (!tokens))
        in (
          tokens := tl (!tokens);
          SOME { id_name = id, id_line = line }
        ) end
    | _ => NONE

fun consume(typ: token_type, message: string): token =
  let val tok = hd (!tokens) 
  in if match typ then tok else error(tok, message)
  end

fun consumeID(message: string): identifier = case #tok_type (hd (!tokens)) of
    IDENTIFIER name => (
      let val tok = hd (!tokens)
      in (
        tokens := tl (!tokens);
        { id_name = name, id_line = #tok_line tok }
      ) end
    )
  | _ => error(hd (!tokens), message)

fun synchronize(): unit =
   if (match SEMICOLON) then ()
   else if (check(EOF)) then ()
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

;;;











fun isVar(LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UUnary _, _), _), _), _), _), _): logic_or): bool = false
  | isVar(LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UCall c, es6), es5), es4), es3), es2), es1)) = 
      es1 = [] andalso es2 = [] andalso es3 = [] andalso es4 = [] andalso es5 = [] andalso es6 = [] (* TODO *)
fun isGet(LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(_, es6), es5), es4), es3), es2), es1): logic_or): bool = 
  es1 = [] andalso es2 = [] andalso es3 = [] andalso es4 = [] andalso es5 = [] andalso es6 = [] (* TODO *)
fun getVarName(_: logic_or): identifier = { id_name = "", id_line = 0 } (* TODO *)
fun getGetName(_: logic_or): identifier = { id_name = "", id_line = 0 } (* TODO *)
fun getGetCall(_: logic_or): call = CCall (PNil, []) (* TODO *)




datatype unary' = 
  UUnary' of int * unary_op * unary 
  | UCall' of call

and call' = CCall' of primary * call_arg list

and call_arg' = 
  CACall' of int * arguments option
| CAField' of identifier

and primary' = 
  PBool' of bool
  | PNil' 
  | PThis' of int
  | PNumber' of int
  | PString' of string
  | PVar' of identifier
  | PParens' of expression
  | PSuper' of identifier





fun expression(): expression = 
  let val expr: logic_or = or()
      val equals = hd (!tokens)
  in if (match(EQUAL)) then 
    let val value = expression()
    in if (isVar expr) then
          EAssign(NONE, getVarName expr, value)
      else if (isGet expr) then
          EAssign(SOME (getGetCall expr), getGetName expr, value)
      else error(equals, "Invalid assignment target.")
    end
  else EOr expr
  end

and or(): logic_or =
  let val expr = xand()
  in LOAnd(expr, orp())
  end

and orp(): (int * logic_and) list =
  let val line = #tok_line (hd (!tokens))
  in if match OR then
      let val right: logic_and = xand()
      in (line, right) :: orp()
      end
    else []
  end

and xand(): logic_and = 
  let val expr = equality()
  in andp(LAEq(expr, []))
  end

and andp(LAEq(e, eqs): logic_and): logic_and =
  let val line = #tok_line (hd (!tokens))
  in if match AND then
      let val right: equality = equality()
      in andp(LAEq(e, eqs @ [(line, right)]))
      end
    else LAEq(e, eqs)
  end

and equality(): equality =
  let val expr: comparison = comparison()
  in equalityp(EQCompare(expr, []))
  end

and equalityp(EQCompare(e, ops): equality): equality =
  let val line = #tok_line (hd (!tokens))
  in if match BANG_EQUAL then
      let val right: comparison = comparison()
      in equalityp(EQCompare(e, ops @ [(line, NEQ, right)]))
      end
    else if match EQUAL_EQUAL then
      let val right: comparison = comparison()
      in equalityp(EQCompare(e, ops @ [(line, EQ, right)]))
      end
    else EQCompare(e, ops)
  end

and comparison(): comparison =
  let val expr: term = term()
  in comparisonp(CTerm(expr, []))
  end

and comparisonp(CTerm(e, ops): comparison): comparison =
  let val line = #tok_line (hd (!tokens))
  in if match GREATER then
      let val right: term = term()
      in comparisonp(CTerm(e, ops @ [(line, GT, right)]))
      end
    else if (match GREATER_EQUAL) then
      let val right: term = term()
      in comparisonp(CTerm(e, ops @ [(line, GTE, right)]))
      end
    else if (match LESS) then
      let val right: term = term()
      in comparisonp(CTerm(e, ops @ [(line, LT, right)]))
      end
    else if (match LESS_EQUAL) then
      let val right: term = term()
      in comparisonp(CTerm(e, ops @ [(line, LTE, right)]))
      end
    else CTerm(e, ops)
  end

and term(): term =
  let val expr: factor = factor()
  in termp(TFactor(expr, []))
  end

and termp(TFactor(e, ops): term): term =
  let val line = #tok_line (hd (!tokens))
  in if match MINUS then
      let val right: factor = factor()
      in termp(TFactor(e, ops @ [(line, MINUSOP, right)]))
      end
    else if match PLUS then
      let val right: factor = factor()
      in termp(TFactor(e, ops @ [(line, PLUSOP, right)]))
      end
    else TFactor(e, ops)
  end

and factor(): factor =
  let val expr: unary = unary()
  in factorp(FUnary(expr, []))
  end

and factorp(FUnary(e, ops): factor): factor =
  let val line = #tok_line (hd (!tokens))
  in if match SLASH then
      let val right: unary = unary()
      in factorp(FUnary(e, ops @ [(line, DIV, right)]))
      end
    else if match STAR then
      let val right: unary = unary()
      in factorp(FUnary(e, ops @ [(line, TIMES, right)]))
      end
    else FUnary(e, ops)
  end

and unary(): unary =
  let val line = #tok_line (hd (!tokens))
  in if (match(BANG)) then
      let val right = unary()
      in UUnary(line, NOT, right)
      end
    else if (match(MINUS)) then
      let val right = unary()
      in UUnary(line, NEG, right)
      end
    else 
      UCall (call())
  end

and call(): call =
  let val expr = primary()
  in callp(CCall(expr, []))
  end

and callp(CCall(e, args): call): call =
  if (match(LEFT_PAREN)) then
    let val expr2 = finishCall(CCall(e, args))
    in callp(expr2)
    end
  else if (match(DOT)) then
    let val name = consumeID("Expect property name after '.'.")
    in callp(CCall(e, args @ [CAField name]))
    end
  else CCall(e, args)

and finishCall(CCall(e, args): call): call =
  let val arguments = if check RIGHT_PAREN then NONE else SOME (finishCallp(0))
      val paren = consume(RIGHT_PAREN, "Expect ')' after arguments.")
  in CCall(e, args @ [CACall(#tok_line paren, arguments)])
  end

and finishCallp(size: int): arguments =
  if (size >= 255) then
    error(hd (!tokens), "Can't have more than 255 arguments.")
  else
    let val expr = expression()
    in if (match(COMMA)) then 
      let val Arguments(e, es) = finishCallp(size + 1) 
      in Arguments(expr, e :: es)
      end
    else Arguments(expr, [])
    end

and primary(): primary =
  let val line = #tok_line (hd (!tokens))
  in 
    if (match(FALSE)) then PBool false
    else if (match(TRUE)) then PBool true
    else if (match(NIL)) then PNil
    else if (match(THIS)) then PThis line
  
    else if (match(LEFT_PAREN)) then
      let val expr = expression()
      in (
        consume(RIGHT_PAREN, "Expect ')' after expression.");
        PParens(expr)
      ) end
  
    else if (match(SUPER)) then
      let val _ = consume(DOT, "Expect '.' after 'super'.")
          val method = consumeID("Expect superclass method name.")
      in PSuper(method)
      end
  
    else case matchNUM() of
        SOME num => PNumber(num)
      | NONE => case matchSTR() of
          SOME str => PString(str)
        | NONE => case matchID() of
            SOME id => PVar id
          | NONE => error(hd (!tokens), "Expect expression.")
  end

;;;

fun printStatement(): statement =
  let val value = expression()
      val _ = consume(SEMICOLON, "Expect ';' after value.")
  in SPrint(value)
  end

fun expressionStatement(): statement =
  let val expr = expression()
      val _ = consume(SEMICOLON, "Expect ';' after expression.")
  in SExpr(expr)
  end

fun returnStatement(line: int): statement =
  let val value: expression option = if (check(SEMICOLON)) then NONE else SOME (expression())
      val _ = consume(SEMICOLON, "Expect ';' after return value.")
  in SReturn(line, value)
  end

fun parameters(size: int): parameters =
  if (size >= 255) then
      error(hd (!tokens), "Can't have more than 255 parameters.")
  else 
    let val token = consumeID("Expect parameter name.")
    in if (match(COMMA)) then 
      let val Parameters (p, ps) = parameters(size + 1) 
      in Parameters (token, p :: ps)
      end
    else Parameters(token, [])
    end

fun varDeclaration(): declaration =
  let val name = consumeID("Expect variable name.")
      val initializer = if (match(EQUAL)) then SOME (expression()) else NONE
   in (
     consume(SEMICOLON, "Expect ';' after variable declaration.");
     DVar(VDecl(name, initializer))
   ) end

fun ifStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'if'.")
      val condition = expression()
      val _ = consume(RIGHT_PAREN, "Expect ')' after if condition.")
      val thenBranch = statement()
      val elseBranch = if (match(ELSE)) then SOME (statement()) else NONE
  in SIf(condition, thenBranch, elseBranch)
  end

and whileStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'while'.")
      val condition = expression()
      val _ = consume(RIGHT_PAREN, "Expect ')' after condition.")
      val body = statement()
  in SWhile(condition, body)
  end

and forStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'for'.")
      val initializer: declaration option  = if (match(VAR)) then
              SOME (varDeclaration())
            else if (match(SEMICOLON)) then NONE
            else SOME (DStat(expressionStatement()))
      val condition: expression = 
            if (check(SEMICOLON)) 
            then EOr (LOAnd (LAEq (EQCompare (CTerm (TFactor (FUnary (UCall (CCall 
              (PBool true, [])), []), []), []), []), []), []))
            else expression() 
      val _ = consume(SEMICOLON, "Expect ';' after loop condition.")
      val increment: expression option = 
            if (check(RIGHT_PAREN)) then NONE
            else SOME (expression())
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
  in 
    if (match(PRINT)) then printStatement()
    else if (match(LEFT_BRACE)) then SBlock(block())
    else if (match(IF)) then ifStatement()
    else if (match(WHILE)) then whileStatement()
    else if (match(FOR)) then forStatement()
    else if (match(RETURN)) then returnStatement(line)
    else expressionStatement()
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
  let val name = consumeID("Expect " ^ kind ^ " name.")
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
  let val name = consumeID("Expect class name.")
      val superclass: identifier option = 
        if (match(LESS)) then SOME (consumeID("Expect superclass name.")) else NONE
      val _ = consume(LEFT_BRACE, "Expect '{' before class body.")
      val methods: function list = methods()
      val _ = consume(RIGHT_BRACE, "Expect '}' after class body.")
  in DClass(name, superclass, methods)
  end

and declaration(): declaration =
  (if (match(VAR)) then varDeclaration()
  else if (match(FUN)) then DFun(function("function"))
  else if (match(CLASS)) then classDeclaration()
  else DStat(statement())) handle ParseError => (
    synchronize();
    DStat(SBlock [])
  )

;;;

fun parse(): declaration list = 
  if (check(EOF)) then [] else declaration() :: parse()
