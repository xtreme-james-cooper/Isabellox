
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























val tokens: token list ref = ref []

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

datatype 'a parse = Parse of 'a | ParseErr of token * string

fun pbind (Parse a : 'a parse) (f : 'a -> 'b parse): 'b parse = f a
  | pbind (ParseErr e) _ = ParseErr e

fun expression(): expression parse = 
  pbind (or()) (fn expr =>
    let val equals = hd (!tokens)
    in if #tok_type equals = EQUAL then (
        tokens := tl (!tokens);
        pbind (expression()) (fn value =>
          (case getRootCall expr of 
              SOME root => (case isVar root of
                SOME x => Parse (EAssign(NONE, x, value))
              | NONE => (case isGet root of
                  SOME (c, x) => Parse (EAssign(SOME c, x, value))
                | NONE => ParseErr(equals, "Invalid assignment target.")))
            | NONE => ParseErr (equals, "Invalid assignment target.")))
      ) else Parse (EOr expr)
    end)

and or(): logic_or parse = 
  pbind (xand()) (fn expr => 
  pbind (orp()) (fn e2 => 
    Parse (LOAnd(expr, e2))))

and orp(): (int * logic_and) list parse =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = OR then (
      tokens := tl (!tokens);
      pbind (xand()) (fn right =>
      pbind (orp()) (fn ands =>
        Parse ((line, right) :: ands)))
  ) else Parse []
  end

and xand(): logic_and parse = 
  pbind (equality()) (fn expr =>
  pbind (andp()) (fn e2 =>
    Parse (LAEq(expr, e2))))

and andp(): (int * equality) list parse =
  let val line = #tok_line (hd (!tokens))
  in if #tok_type (hd (!tokens)) = AND then (
      tokens := tl (!tokens);
      pbind (equality()) (fn right =>
      pbind (andp()) (fn e =>
        Parse ((line, right) :: e)))
  ) else Parse []
  end

and equality(): equality parse = 
  pbind (comparison()) (fn expr =>
  pbind (equalityp()) (fn e2 =>
    Parse (EQCompare(expr, e2))))

and equalityp(): (int * equality_op * comparison) list parse =
  let val line = #tok_line (hd (!tokens))
      val opp = case #tok_type (hd (!tokens)) of
            BANG_EQUAL => SOME NEQ
          | EQUAL_EQUAL => SOME EQ
          | _ => NONE
  in case opp of
      SOME opp => (
        tokens := tl (!tokens);
        pbind (comparison()) (fn right =>
        pbind (equalityp()) (fn e =>
          Parse ((line, opp, right) :: e)))
      )
    | NONE => Parse []
  end

and comparison(): comparison parse = 
  pbind (term()) (fn expr =>
  pbind (comparisonp()) (fn e2 =>
    Parse (CTerm(expr, e2))))

and comparisonp(): (int * comparison_op * term) list parse =
  let val line = #tok_line (hd (!tokens))
      val opp = case #tok_type (hd (!tokens)) of
            GREATER => SOME GT
          | GREATER_EQUAL => SOME GTE
          | LESS => SOME LT
          | LESS_EQUAL => SOME LTE
          | _ => NONE
  in case opp of
      SOME opp => (
        tokens := tl (!tokens);
        pbind (term()) (fn right =>
        pbind (comparisonp()) (fn e =>
          Parse ((line, opp, right) :: e)))
      ) 
    | NONE => Parse []
  end

and term(): term parse = 
  pbind (factor()) (fn expr =>
  pbind (termp()) (fn e2 =>
    Parse (TFactor(expr, e2))))

and termp(): (int * term_op * factor) list parse =
  let val line = #tok_line (hd (!tokens))
      val opp = case #tok_type (hd (!tokens)) of
            MINUS => SOME MINUSOP
          | PLUS => SOME PLUSOP
          | _ => NONE
  in case opp of
        SOME opp => (
          tokens := tl (!tokens);
          pbind (factor()) (fn right =>
          pbind (termp()) (fn e =>
            Parse ((line, opp, right) :: e)))
        )
      | NONE => Parse []
  end

and factor(): factor parse = 
  pbind (unary()) (fn expr =>
  pbind (factorp()) (fn e2 =>
    Parse (FUnary(expr, e2))))

and factorp(): (int * factor_op * unary) list parse =
  let val line = #tok_line (hd (!tokens))
      val opp = case #tok_type (hd (!tokens)) of
            SLASH => SOME DIV
          | STAR => SOME TIMES
          | _ => NONE
  in case opp of
        SOME opp => (
          tokens := tl (!tokens);
          pbind (unary()) (fn u =>
          pbind (factorp()) (fn f =>
            Parse ((line, opp, u) :: f)))
        )
      | NONE => Parse []
  end

and unary(): unary parse =
  let val line = #tok_line (hd (!tokens))
      val opp = case #tok_type (hd (!tokens)) of
          BANG => SOME NOT
        | MINUS => SOME NEG
        | _ => NONE
  in case opp of
      SOME opp => (
        tokens := tl (!tokens);
        pbind (unary()) (fn u => 
          Parse (UUnary(line, opp, u)))
      )
    | NONE => 
        pbind (call()) (fn c =>
          Parse (UCall c))
  end

and call(): call parse = 
  pbind (primary()) (fn expr =>
  pbind (callp()) (fn args => 
    Parse (CCall(expr, args))))

and callp(): call_arg list parse = case #tok_type (hd (!tokens)) of
      LEFT_PAREN => (
        tokens := tl (!tokens);
        case #tok_type (hd (!tokens)) of
            RIGHT_PAREN =>
              let val tok = hd (!tokens) 
              in pbind (callp()) (fn args =>
                   Parse (CACall(#tok_line tok, NONE) :: args))
              end
         | _ => 
            pbind (finishCallp(0)) (fn arguments =>
              let val tok = hd (!tokens) 
              in case #tok_type tok of
                  RIGHT_PAREN => (
                    tokens := tl (!tokens);
                    pbind (callp()) (fn args =>
                       Parse (CACall(#tok_line tok, SOME arguments) :: args))
                  )
                | _ => ParseErr (tok, "Expect ')' after arguments.")
              end)
      )
    | DOT => (
        tokens := tl (!tokens);
        case #tok_type (hd (!tokens)) of
          IDENTIFIER name =>
            let val name = { id_name = name, id_line = #tok_line (hd (!tokens)) } 
            in (
              tokens := tl (!tokens);
              pbind (callp()) (fn args =>
                Parse (CAField name :: args))
            ) end
        | _ => ParseErr(hd (!tokens), "Expect property name after '.'.")
      )
    | _ => Parse []  

and finishCallp(size: int): arguments parse =
  if (size >= 255) then
    ParseErr (hd (!tokens), "Can't have more than 255 arguments.")
  else 
    pbind (expression()) (fn expr =>
      if #tok_type (hd (!tokens)) = COMMA then (
        tokens := tl (!tokens);
        pbind (finishCallp(size + 1)) (fn (Arguments(e, es)) =>
          Parse (Arguments(expr, e :: es)))
      ) else Parse (Arguments(expr, [])))

and primary(): primary parse =
  let val line = #tok_line (hd (!tokens))
  in case #tok_type (hd (!tokens)) of
      FALSE => (
          tokens := tl (!tokens);
          Parse (PBool false)
      ) 
    | TRUE => (
        tokens := tl (!tokens);
        Parse (PBool true)
      ) 
    | NIL => (
        tokens := tl (!tokens);
        Parse PNil
      ) 
    | THIS => (
        tokens := tl (!tokens);
        Parse (PThis line)
      )
    | LEFT_PAREN => (
        tokens := tl (!tokens);
        pbind (expression()) (fn expr =>
          let val tok = hd (!tokens) 
          in if #tok_type tok = RIGHT_PAREN then (
              tokens := tl (!tokens);
              Parse (PParens(expr))
          ) else ParseErr (tok, "Expect ')' after expression.")
          end)
      )
    | SUPER => (
        tokens := tl (!tokens);
        let val tok = hd (!tokens) 
        in if #tok_type tok = DOT then (
            tokens := tl (!tokens);
            case #tok_type (hd (!tokens)) of
                IDENTIFIER name =>
                  let val tok = hd (!tokens)
                  in (
                    tokens := tl (!tokens);
                    Parse (PSuper { id_name = name, id_line = #tok_line tok })
                  ) end
              | _ => ParseErr (hd (!tokens), "Expect superclass method name.")
        ) else ParseErr (tok, "Expect '.' after 'super'.")
        end
      )
    | NUMBER num => (
        tokens := tl (!tokens);
        Parse (PNumber(num))
      ) 
    | STRING str => (
        tokens := tl (!tokens);
        Parse (PString(str))
      ) 
    | IDENTIFIER id =>
        let val line = #tok_line (hd (!tokens))
        in (
          tokens := tl (!tokens);
          Parse (PVar { id_name = id, id_line = line })
        ) end
    | _ => ParseErr (hd (!tokens), "Expect expression.")
  end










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

fun printStatement(): statement =
  let val value = (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
      val _ = consume(SEMICOLON, "Expect ';' after value.")
  in SPrint(value)
  end

fun expressionStatement(): statement =
  let val expr = (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
      val _ = consume(SEMICOLON, "Expect ';' after expression.")
  in SExpr(expr)
  end

fun returnStatement(line: int): statement =
  let val value: expression option = 
            if (check(SEMICOLON)) then NONE 
            else SOME (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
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
              SOME (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
            ) else NONE
     in (
     consume(SEMICOLON, "Expect ';' after variable declaration.");
     DVar(VDecl(name, initializer))
   ) end

fun ifStatement(): statement =
  let val _ = consume(LEFT_PAREN, "Expect '(' after 'if'.")
      val condition = (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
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
      val condition = (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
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
            else (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
      val _ = consume(SEMICOLON, "Expect ';' after loop condition.")
      val increment: expression option = 
            if (check(RIGHT_PAREN)) then NONE
            else SOME (case expression() of Parse e => e | ParseErr (t, s) => error(t, s))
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
