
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

fun consume(typ: token_type, message: string): token =
  let val tok = hd (!tokens) 
  in if #tok_type tok = typ then (
      tokens := tl (!tokens);
      tok
  ) else error(tok, message)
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

;;;








fun getRootCall (LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UCall c, l6), l5), l4), l3), l2), l1)): call option = 
      if l1 = [] andalso l2 = [] andalso l3 = [] andalso l4 = [] andalso l5 = [] andalso l6 = [] 
      then SOME c 
      else NONE
  | getRootCall (LOAnd(LAEq(EQCompare(CTerm(TFactor(FUnary(UUnary _, _), _), _), _), _), _)) = NONE

fun isVarp (PThis line: primary): identifier option = SOME { id_name = "this", id_line = line }
  | isVarp (PVar x) = SOME x
  | isVarp _ = NONE

fun isVar(CCall(p, args) : call): identifier option = if args = [] then isVarp p else NONE 

fun isGeta ([]: call_arg list): (call_arg list * identifier) option = NONE
  | isGeta (CACall k :: args) = (case isGeta args of
      SOME (args, x) => SOME (CACall k :: args, x)
    | NONE => NONE)
  | isGeta (CAField x :: args) = if args = [] then SOME ([], x) else (case isGeta args of
      SOME (args, x) => SOME (CAField x :: args, x)
    | NONE => NONE)

fun isGet(CCall(p, args) : call): (call * identifier) option = (case isGeta args of
    SOME (args, x) => SOME (CCall(p, args), x)
  | NONE => NONE)

fun expression(): expression = 
  let val expr: logic_or = or()
      val equals = hd (!tokens)
  in if #tok_type equals = EQUAL then (
      tokens := tl (!tokens);
      let val value = expression()
          val root = case getRootCall(expr) of 
                SOME c => c 
              | NONE => error(equals, "Invalid assignment target.")
      in case isVar root of
          SOME x => EAssign(NONE, x, value)
        | NONE => (case isGet root of
            SOME (c, x) => EAssign(SOME c, x, value)
          | NONE => error(equals, "Invalid assignment target."))
      end
    ) else EOr expr
  end

and or(): logic_or =
  let val expr = xand()
  in LOAnd(expr, orp())
  end

and orp(): (int * logic_and) list =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = OR then (
      tokens := tl (!tokens);
      let val right: logic_and = xand()
      in (line, right) :: orp()
      end
  ) else []
  end

and xand(): logic_and = 
  let val expr = equality()
  in LAEq(expr, andp())
  end

and andp(): (int * equality) list =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = AND then (
      tokens := tl (!tokens);
      let val right: equality = equality()
      in (line, right) :: andp()
      end
  ) else []
  end

and equality(): equality =
  let val expr: comparison = comparison()
  in EQCompare(expr, equalityp())
  end

and equalityp(): (int * equality_op * comparison) list =
  let val line = #tok_line (hd (!tokens))
  in case #tok_type (hd (!tokens)) of
      BANG_EQUAL => (
        tokens := tl (!tokens);
        let val right: comparison = comparison()
        in (line, NEQ, right) :: equalityp()
        end
      )
    | EQUAL_EQUAL => (
        tokens := tl (!tokens);
        let val right: comparison = comparison()
        in (line, EQ, right) :: equalityp()
        end
      )
    | _ => []
  end

and comparison(): comparison =
  let val expr: term = term()
  in CTerm(expr, comparisonp())
  end

and comparisonp(): (int * comparison_op * term) list =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = GREATER then (
      tokens := tl (!tokens);
      let val right: term = term()
      in (line, GT, right) :: comparisonp()
      end
  ) else if #tok_type (hd (!tokens)) = GREATER_EQUAL then (
      tokens := tl (!tokens);
      let val right: term = term()
      in (line, GTE, right) :: comparisonp()
      end
  ) else if #tok_type (hd (!tokens)) = LESS then (
      tokens := tl (!tokens);
      let val right: term = term()
      in (line, LT, right) :: comparisonp()
      end
  ) else if #tok_type (hd (!tokens)) = LESS_EQUAL then (
      tokens := tl (!tokens);
      let val right: term = term()
      in (line, LTE, right) :: comparisonp()
      end
  ) else []
  end

and term(): term =
  let val expr: factor = factor()
  in TFactor(expr, termp())
  end

and termp(): (int * term_op * factor) list =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = MINUS then (
      tokens := tl (!tokens);
      let val right: factor = factor()
      in (line, MINUSOP, right) :: termp()
      end
  ) else if #tok_type (hd (!tokens)) = PLUS then (
      tokens := tl (!tokens);
      let val right: factor = factor()
      in (line, PLUSOP, right) :: termp()
      end
  ) else []
  end

and factor(): factor =
  let val expr: unary = unary()
  in FUnary(expr, factorp())
  end

and factorp(): (int * factor_op * unary) list =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = SLASH then (
      tokens := tl (!tokens);
      let val right: unary = unary()
      in (line, DIV, right) :: factorp()
      end
  ) else if #tok_type (hd (!tokens)) = STAR then (
      tokens := tl (!tokens);
      let val right: unary = unary()
      in (line, TIMES, right) :: factorp()
      end
  ) else []
  end

and unary(): unary =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = BANG then (
      tokens := tl (!tokens);
      let val right = unary()
      in UUnary(line, NOT, right)
      end
  ) else if #tok_type (hd (!tokens)) = MINUS then (
      tokens := tl (!tokens);
      let val right = unary()
      in UUnary(line, NEG, right)
      end
  ) else 
      UCall (call())
  end

and call(): call =
  let val expr = primary()
  in CCall(expr, callp())
  end

and callp(): call_arg list =
  if #tok_type (hd (!tokens)) = LEFT_PAREN then (
      tokens := tl (!tokens);
      let val arguments = if check RIGHT_PAREN then NONE else SOME (finishCallp(0))
          val paren = consume(RIGHT_PAREN, "Expect ')' after arguments.")
      in CACall(#tok_line paren, arguments) :: callp()
      end
  ) else if #tok_type (hd (!tokens)) = DOT then (
      tokens := tl (!tokens);
      let val name = consumeID("Expect property name after '.'.")
      in CAField name :: callp()
      end
  ) else []  

and finishCallp(size: int): arguments =
  if (size >= 255) then
    error(hd (!tokens), "Can't have more than 255 arguments.")
  else
    let val expr = expression()
    in if #tok_type (hd (!tokens)) = COMMA then (
      tokens := tl (!tokens);
      let val Arguments(e, es) = finishCallp(size + 1) 
      in Arguments(expr, e :: es)
      end
    ) else Arguments(expr, [])
    end

and primary(): primary =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = FALSE then (
      tokens := tl (!tokens);
      PBool false
  ) else if #tok_type (hd (!tokens)) = TRUE then (
      tokens := tl (!tokens);
      PBool true
  ) else if #tok_type (hd (!tokens)) = NIL then (
      tokens := tl (!tokens);
      PNil
  ) else if #tok_type (hd (!tokens)) = THIS then (
      tokens := tl (!tokens);
      PThis line
  
  ) else if #tok_type (hd (!tokens)) = LEFT_PAREN then (
      tokens := tl (!tokens);
      let val expr = expression()
      in (
        consume(RIGHT_PAREN, "Expect ')' after expression.");
        PParens(expr)
      ) end
  
  ) else if #tok_type (hd (!tokens)) = SUPER then (
      tokens := tl (!tokens);
      let val _ = consume(DOT, "Expect '.' after 'super'.")
          val method = consumeID("Expect superclass method name.")
      in PSuper(method)
      end
  
  ) else case #tok_type (hd (!tokens)) of
        NUMBER num => (
          tokens := tl (!tokens);
          PNumber(num)
        ) 
      | STRING str => (
          tokens := tl (!tokens);
          PString(str)
        ) 
      | IDENTIFIER id =>
          let val line = #tok_line (hd (!tokens))
          in (
            tokens := tl (!tokens);
            PVar { id_name = id, id_line = line }
          ) end
      | _ => error(hd (!tokens), "Expect expression.")
  end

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
    in if #tok_type (hd (!tokens)) = COMMA then (
      tokens := tl (!tokens);
      let val Parameters (p, ps) = parameters(size + 1) 
      in Parameters (token, p :: ps)
      end
    ) else Parameters(token, [])
    end

fun varDeclaration(): declaration =
  let val name = consumeID("Expect variable name.")
      val initializer = 
            if #tok_type (hd (!tokens)) = EQUAL then (
              tokens := tl (!tokens);
              SOME (expression())
            ) else NONE
     in (
     consume(SEMICOLON, "Expect ';' after variable declaration.");
     DVar(VDecl(name, initializer))
   ) end

fun ifStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'if'.")
      val condition = expression()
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
      val condition = expression()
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
        if #tok_type (hd (!tokens)) = LESS then (
          tokens := tl (!tokens);
          SOME (consumeID("Expect superclass name."))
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
