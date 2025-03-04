theory Parser
  imports Syntax
begin

section \<open>Parsing\<close>

text \<open>A parser is not strictly necessary for our semantics, which operates at the level of programs
rather than textual representations of programs, but it will be useful for testing later and, 
besides, allows us to validate the claim in the last section about the accuracy of the syntax. 
Still, the parser isn't the main point of interest of this paper, so we blast through it quickly and 
without much commentary, based on the scanner and parser from the jlox interpreter in the book.\<close>

text \<open>We do need a couple of non-standard-library functions, though.\<close>

consts 
  char_is_digit :: "char \<Rightarrow> bool"
  char_is_alphanumeric :: "char \<Rightarrow> bool"
  char_is_whitespace :: "char \<Rightarrow> bool"

text \<open>First, the tokenizer.\<close>

datatype token_type = 
  LEFT_PAREN | RIGHT_PAREN | LEFT_BRACE | RIGHT_BRACE | COMMA | DOT | MINUS | PLUS | SEMICOLON 
  | SLASH | STAR | BANG | BANG_EQUAL | EQUAL | EQUAL_EQUAL | GREATER | GREATER_EQUAL | LESS 
  | LESS_EQUAL | AND | CLASS | ELSE | FALSE | FUN | FOR | IF | NIL | OR | PRINT | RETURN | SUPER 
  | THIS | TRUE | VAR | WHILE 
  | IDENTIFIER string
  | STRING string
  | NUMBER double
  | EOF

datatype token = Tok (tok_type: token_type) (tok_line: nat)

primrec print_token :: "token_type \<Rightarrow> string" where
  "print_token LEFT_PAREN = ''(''"
| "print_token RIGHT_PAREN = '')''"
| "print_token LEFT_BRACE = ''{''"
| "print_token RIGHT_BRACE = ''}''"
| "print_token COMMA = '',''"
| "print_token DOT = ''.''"
| "print_token MINUS = ''-''"
| "print_token PLUS = ''+''"
| "print_token SEMICOLON = '';''"
| "print_token SLASH = ''/''"
| "print_token STAR = ''*''"
| "print_token BANG = ''!''"
| "print_token BANG_EQUAL = ''!=''"
| "print_token EQUAL = ''=''"
| "print_token EQUAL_EQUAL = ''==''"
| "print_token GREATER = ''>''"
| "print_token GREATER_EQUAL = ''>=''"
| "print_token LESS = ''<''"
| "print_token LESS_EQUAL = ''<=''"
| "print_token AND = ''and''"
| "print_token CLASS = ''class''"
| "print_token ELSE = ''else''"
| "print_token FALSE = ''false''"
| "print_token FUN = ''fun''"
| "print_token FOR = ''for''"
| "print_token IF = ''if''"
| "print_token NIL = ''nil''"
| "print_token OR = ''or''"
| "print_token PRINT = ''print''"
| "print_token RETURN = ''return''"
| "print_token SUPER = ''super''"
| "print_token THIS = ''this''"
| "print_token TRUE = ''true''"
| "print_token VAR = ''var''"
| "print_token WHILE = ''while''"
| "print_token (IDENTIFIER x) = x"
| "print_token (STRING s) = s"
| "print_token (NUMBER d) = double_to_string d"
| "print_token EOF = ''end''"

lemma scanner_dropWhile_length_lemma [simp]: "s \<noteq> [] \<Longrightarrow> 
    length (dropWhile p (tl s)) < Suc (length s)"
  by (induction s) (simp_all add: le_imp_less_Suc length_dropWhile_le less_SucI)

lemma scanner_dropWhile_cons_lemma [simp]: "dropWhile p s = a # s' \<Longrightarrow> length s' < Suc (length s)"
  by (induction s) (simp_all split: if_splits)

lemma scanner_dropWhile_member_lemma [simp]: "a \<in> set s \<Longrightarrow> 
    length (dropWhile ((\<noteq>) a) s) - Suc 0 < Suc (length s)"
  by (induction s) auto

text \<open>To save ourselves a little bit of trouble with the Isabelle termination checker, we scan the 
input string twice - first for errors, and then for tokenization. This is inefficient but only 
linearly so.\<close>

function scan_for_errors :: "string \<Rightarrow> nat \<rightharpoonup> string" where
  "scan_for_errors [] line = None"
| "scan_for_errors (ch # s) line = (case ch of 
      CHR ''('' \<Rightarrow> scan_for_errors s line
    | CHR '')'' \<Rightarrow> scan_for_errors s line
    | CHR ''{'' \<Rightarrow> scan_for_errors s line
    | CHR ''}'' \<Rightarrow> scan_for_errors s line
    | CHR '','' \<Rightarrow> scan_for_errors s line
    | CHR ''.'' \<Rightarrow> scan_for_errors s line
    | CHR ''-'' \<Rightarrow> scan_for_errors s line
    | CHR ''+'' \<Rightarrow> scan_for_errors s line
    | CHR '';'' \<Rightarrow> scan_for_errors s line
    | CHR ''*'' \<Rightarrow> scan_for_errors s line
    | CHR ''!'' \<Rightarrow> scan_for_errors s line
    | CHR ''='' \<Rightarrow> scan_for_errors s line
    | CHR ''<'' \<Rightarrow> scan_for_errors s line
    | CHR ''>'' \<Rightarrow> scan_for_errors s line
    | CHR ''/'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''/'' 
        then scan_for_errors (dropWhile ((\<noteq>) CHR 10) (tl s)) line 
        else scan_for_errors s line
    | CHR '' '' \<Rightarrow> scan_for_errors s line
    | CHR 9 \<Rightarrow> scan_for_errors s line
    | CHR 10 \<Rightarrow> scan_for_errors s (Suc line)
    | CHR 13 \<Rightarrow> scan_for_errors s line
    | CHR ''\"'' \<Rightarrow> (case dropWhile ((\<noteq>) CHR ''\"'') s of
        [] \<Rightarrow> Some (scan_error line ''Unterminated string.'')
      | _ # s' \<Rightarrow> scan_for_errors s' line)
    | _ \<Rightarrow> 
        if char_is_digit ch 
        then scan_for_errors (dropWhile char_is_digit s) line
        else if char_is_alphanumeric ch
        then scan_for_errors (dropWhile char_is_alphanumeric s) line
        else Some (scan_error line ''Unexpected character.''))"
  by pat_completeness auto
termination
  by (relation "measure (length \<circ> fst)") (simp_all add: le_imp_less_Suc length_dropWhile_le)

definition keyword_map :: "string \<Rightarrow> token_type" where
  "keyword_map \<equiv> (\<lambda>s. IDENTIFIER s)(''and'' := AND, ''class'' := CLASS, ''else'' := ELSE, 
    ''false'' := FALSE, ''for'' := FOR, ''fun'' := FUN, ''if'' := IF, ''nil'' := NIL, ''or'' := OR, 
      ''print'' := PRINT, ''return'' := RETURN, ''super'' := SUPER, ''this'' := THIS, 
        ''true'' := TRUE, ''var'' := VAR, ''while'' := WHILE)"

function scan_tokens' :: "string \<Rightarrow> nat \<Rightarrow> token list" where
  "scan_tokens' [] line = [Tok EOF line]"
| "scan_tokens' (ch # s) line = (case ch of 
      CHR ''('' \<Rightarrow> Tok LEFT_PAREN line # scan_tokens' s line
    | CHR '')'' \<Rightarrow> Tok RIGHT_PAREN line # scan_tokens' s line
    | CHR ''{'' \<Rightarrow> Tok LEFT_BRACE line # scan_tokens' s line
    | CHR ''}'' \<Rightarrow> Tok RIGHT_BRACE line # scan_tokens' s line
    | CHR '','' \<Rightarrow> Tok COMMA line # scan_tokens' s line
    | CHR ''.'' \<Rightarrow> Tok DOT line # scan_tokens' s line
    | CHR ''-'' \<Rightarrow> Tok MINUS line # scan_tokens' s line
    | CHR ''+'' \<Rightarrow> Tok PLUS line # scan_tokens' s line
    | CHR '';'' \<Rightarrow> Tok SEMICOLON line # scan_tokens' s line
    | CHR ''*'' \<Rightarrow> Tok STAR line # scan_tokens' s line
    | CHR ''!'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok BANG_EQUAL line # scan_tokens' (tl s) line 
        else Tok BANG line # scan_tokens' s line
    | CHR ''='' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok EQUAL_EQUAL line # scan_tokens' (tl s) line 
        else Tok EQUAL line # scan_tokens' s line
    | CHR ''<'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok LESS_EQUAL line # scan_tokens' (tl s) line 
        else Tok LESS line # scan_tokens' s line
    | CHR ''>'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok GREATER_EQUAL line # scan_tokens' (tl s) line 
        else Tok GREATER line # scan_tokens' s line
    | CHR ''/'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''/'' 
        then scan_tokens' (dropWhile ((\<noteq>) CHR 10) (tl s)) line 
        else Tok SLASH line # scan_tokens' s line
    | CHR '' '' \<Rightarrow> scan_tokens' s line
    | CHR 9 \<Rightarrow> scan_tokens' s line
    | CHR 10 \<Rightarrow> scan_tokens' s (Suc line)
    | CHR 13 \<Rightarrow> scan_tokens' s line
    | CHR ''\"'' \<Rightarrow> 
        let s' = dropWhile ((\<noteq>) CHR ''\"'') s
        in if s' = [] then undefined
           else Tok (STRING (takeWhile ((\<noteq>) CHR ''\"'') s)) line # scan_tokens' (tl s') line
    | _ \<Rightarrow> 
        if char_is_digit ch 
        then Tok (NUMBER (string_to_double (takeWhile char_is_digit s))) line # 
          scan_tokens' (dropWhile char_is_digit s) line
        else if char_is_alphanumeric ch
        then Tok (keyword_map (takeWhile char_is_alphanumeric s)) line # 
          scan_tokens' (dropWhile char_is_alphanumeric s) line
        else undefined)"
  by pat_completeness auto
termination
  by (relation "measure (length \<circ> fst)") (simp_all add: le_imp_less_Suc length_dropWhile_le)

definition scan_tokens :: "string \<Rightarrow> token list + string" where
  "scan_tokens s \<equiv> (case scan_for_errors s 0 of 
      Some e \<Rightarrow> Inr e
    | None \<Rightarrow> Inl (scan_tokens' s 0))"

text \<open>Second, the parser proper.\<close>

fun parse_decls :: "token list \<Rightarrow> declaration list \<times> token list + string" where
  "parse_decls toks = (if toks = [] then Inl ([], []) else case parse_decl toks of
      Inl (decl, toks') \<Rightarrow> (case parse_decls toks' of
        Inl (decls, toks'') \<Rightarrow> Inl (decl # decls, toks'')
      | Inr err \<Rightarrow> Inr err)
    | Inr err \<Rightarrow> Inr err)"

definition parse :: "string \<Rightarrow> program + string" where
  "parse s \<equiv> (case scan_tokens s of
      Inl toks \<Rightarrow> (case parse_decls toks of
        Inl (decls, toks) \<Rightarrow> Inl (Prog decls)
      | Inr err \<Rightarrow> Inr err)
    | Inr err \<Rightarrow> Inr err)"

(* 

class Parser(private val tokens: List<Token>) {
    private fun declaration(): Decl {
        try {
            return if (match(TokenType.VAR)) varDeclaration()
            else if (match(TokenType.FUN)) function("function")
            else if (match(TokenType.CLASS)) classDeclaration()
            else Decl.Statement(statement())
        } catch (error: ParseError) {
            synchronize()
            return Decl.Statement(Stmt.Expression(Expr.Literal(LiteralValue.NIL)))
        }
    }

    private fun varDeclaration(): Decl {
        val name = consumeID("Expect variable name.")
        val initializer = 
            if (match(TokenType.EQUAL)) expression() else Expr.Literal(LiteralValue.NIL)

        consume(TokenType.SEMICOLON, "Expect ';' after variable declaration.")
        return Decl.Var(name, initializer)
    }

    private fun function(kind: String): Decl.Function {
        val name = consumeID("Expect $kind name.")

        consume(TokenType.LEFT_PAREN, "Expect '(' after $kind name.")
        val params: List<Name> = 
            if (!check(TokenType.RIGHT_PAREN)) parameters(0) else listOf()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after parameters.")

        consume(TokenType.LEFT_BRACE, "Expect '{' before $kind body.")
        val body = block()
        return Decl.Function(name, params, body)
    }

    private fun parameters(size: Int): List<Name> =
        if (size >= 255)
            error(tokens[current], "Can't have more than 255 parameters.")
        else {
            val token = consumeID("Expect parameter name.")
            if (match(TokenType.COMMA)) listOf(token) + parameters(size + 1) else listOf(token)
        }

    private fun classDeclaration(): Decl {
        val name = consumeID("Expect class name.")

        val superclass: Name? = 
            if (match(TokenType.LESS)) consumeID("Expect superclass name.")
            else null

        consume(TokenType.LEFT_BRACE, "Expect '{' before class body.")

        val methods: List<Decl.Function> = methods()

        consume(TokenType.RIGHT_BRACE, "Expect '}' after class body.")

        return Decl.Class(name, superclass, methods)
    }

    private fun methods(): List<Decl.Function> =
        if (!check(TokenType.RIGHT_BRACE) && !check(TokenType.EOF))
            listOf(function("method")) + methods()
        else
            listOf()

    private fun statement(): Stmt =
        if (match(TokenType.PRINT)) printStatement()
        else if (match(TokenType.LEFT_BRACE)) Stmt.Block(block())
        else if (match(TokenType.IF)) ifStatement()
        else if (match(TokenType.WHILE)) whileStatement()
        else if (match(TokenType.FOR)) forStatement()
        else if (match(TokenType.RETURN)) returnStatement()
        else expressionStatement()

    private fun printStatement(): Stmt {
        val value = expression()
        consume(TokenType.SEMICOLON, "Expect ';' after value.")
        return Stmt.Print(value)
    }

    private fun block(): List<Decl> {
        val statements: List<Decl> = blockDecls()

        consume(TokenType.RIGHT_BRACE, "Expect '}' after block.")
        return statements
    }

    private fun blockDecls(): List<Decl> =
        if (!check(TokenType.RIGHT_BRACE) && !check(TokenType.EOF))
            listOf(declaration()) + blockDecls()
        else
            listOf()

    private fun expressionStatement(): Stmt {
        val expr = expression()
        consume(TokenType.SEMICOLON, "Expect ';' after expression.")
        return Stmt.Expression(expr)
    }

    private fun ifStatement(): Stmt {
        consume(TokenType.LEFT_PAREN, "Expect '(' after 'if'.")
        val condition = expression()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after if condition.")

        val thenBranch = statement()
        val elseBranch = if (match(TokenType.ELSE)) statement() else Stmt.Block(listOf())

        return Stmt.If(condition, thenBranch, elseBranch)
    }

    private fun whileStatement(): Stmt {
        consume(TokenType.LEFT_PAREN, "Expect '(' after 'while'.")
        val condition = expression()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after condition.")
        val body = statement()

        return Stmt.While(condition, body)
    }

    private fun forStatement(): Stmt {
        consume(TokenType.LEFT_PAREN, "Expect '(' after 'for'.")

        val initializer = if (match(TokenType.VAR)) {
            varDeclaration()
        } else if (!match(TokenType.SEMICOLON)) {
            Decl.Statement(expressionStatement())
        } else {
            null
        }

        val condition = 
            if (!check(TokenType.SEMICOLON)) expression() 
            else Expr.Literal(LiteralValue.BOOLEAN(true))
        consume(TokenType.SEMICOLON, "Expect ';' after loop condition.")

        val increment: Expr? = 
            if (check(TokenType.RIGHT_PAREN)) null
            else expression()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after for clauses.")

        val body = statement()

        val body2 = 
            if (increment != null)
                Stmt.Block(listOf(Decl.Statement(body), Decl.Statement(Stmt.Expression(increment))))
            else
                body

        val body3 = Stmt.While(condition, body2)

        return if (initializer != null) {
            Stmt.Block(listOf(initializer, Decl.Statement(body3)))
        } else
            body3
    }

    private fun returnStatement(): Stmt {
        val keyword = previous()
        val value: Expr? = if (check(TokenType.SEMICOLON)) null else expression()

        consume(TokenType.SEMICOLON, "Expect ';' after return value.")
        return Stmt.Return(keyword.line, value)
    }

    private fun expression(): Expr {
        return assignment()
    }

    private fun assignment(): Expr {
        val expr: Expr = or()

        if (match(TokenType.EQUAL)) {
            val equals = previous()
            val value = assignment()

            if (expr is Expr.Variable) {
                return Expr.Assign(expr.name, value)
            } else if (expr is Expr.Get) {
                return Expr.Set(expr.obj, expr.name, value)
            }

            error(equals, "Invalid assignment target.")
        }

        return expr
    }

    private fun or(): Expr {
        val expr = and()
        return orp(expr)
    }

    private fun orp(expr: Expr): Expr =
        if (match(TokenType.OR)) {
            val right: Expr = and()
            orp(Expr.Logical(expr, LogicalOp.Or, right))
        } else {
            expr
        }

    private fun and(): Expr {
        val expr = equality()
        return andp(expr)
    }

    private fun andp(expr: Expr): Expr =
        if (match(TokenType.AND)) {
            val right = equality()
            andp(Expr.Logical(expr, LogicalOp.And, right))
        } else {
            expr
        }

    private fun equality(): Expr {
        val expr: Expr = comparison()
        return equalityp(expr)
    }

    private fun equalityp(expr: Expr): Expr =
        if (match(TokenType.BANG_EQUAL, TokenType.EQUAL_EQUAL)) {
            val operator: Token = previous()
            val right: Expr = comparison()
            equalityp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun comparison(): Expr {
        val expr: Expr = term()
        return comparisonp(expr)
    }

    private fun comparisonp(expr: Expr): Expr =
        if (match(TokenType.GREATER, TokenType.GREATER_EQUAL, TokenType.LESS, TokenType.LESS_EQUAL)) {
            val operator = previous()
            val right: Expr = term()
            comparisonp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun term(): Expr {
        val expr: Expr = factor()
        return termp(expr)
    }

    private fun termp(expr: Expr): Expr =
        if (match(TokenType.MINUS, TokenType.PLUS)) {
            val operator = previous()
            val right: Expr = factor()
            termp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun factor(): Expr {
        val expr: Expr = unary()
        return factorp(expr)
    }

    private fun factorp(expr: Expr): Expr =
        if (match(TokenType.SLASH, TokenType.STAR)) {
            val operator = previous()
            val right: Expr = unary()
            factorp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun tokenToBinop(operator: Token): Binop {
        return when (operator.type) {
            TokenType.MINUS -> Binop.Minus
            TokenType.PLUS -> Binop.Plus
            TokenType.SLASH -> Binop.Div
            TokenType.STAR -> Binop.Times
            TokenType.BANG_EQUAL -> Binop.Neq
            TokenType.EQUAL_EQUAL -> Binop.Eq
            TokenType.GREATER -> Binop.GT
            TokenType.GREATER_EQUAL -> Binop.GTE
            TokenType.LESS -> Binop.LT
            TokenType.LESS_EQUAL -> Binop.LTE
            else -> Binop.Eq //Impossible
        }
    }

    private fun unary(): Expr =
        if (match(TokenType.BANG)) {
            val right = unary()
            Expr.Unary(Unop.Not, previous().line, right)
        } else if (match(TokenType.MINUS)) {
            val right = unary()
            Expr.Unary(Unop.Neg, previous().line, right)
        } else {
            call()
        }

    private fun call(): Expr {
        val expr = primary()
        return callp(expr)
    }

    private fun callp(expr: Expr): Expr =
        if (match(TokenType.LEFT_PAREN)) {
            val expr2 = finishCall(expr)
            callp(expr2)
        } else if (match(TokenType.DOT)) {
            val name = consumeID("Expect property name after '.'.")
            callp(Expr.Get(expr, name))
        } else {
            expr
        }

    private fun finishCall(callee: Expr): Expr {
        val arguments = if (!check(TokenType.RIGHT_PAREN)) finishCallp(0) else listOf()
        val paren = consume(TokenType.RIGHT_PAREN, "Expect ')' after arguments.")
        return Expr.Call(callee, paren.line, arguments)
    }

    private fun finishCallp(size: Int): List<Expr> =
        if (size >= 255) {
            error(tokens[current], "Can't have more than 255 arguments.")
        } else {
            val expr = expression()
            if (match(TokenType.COMMA)) listOf(expr) + finishCallp(size + 1) else listOf(expr)
        }
    
    private fun primary(): Expr =
        if (match(TokenType.FALSE)) Expr.Literal(LiteralValue.BOOLEAN(false))
        else if (match(TokenType.TRUE)) Expr.Literal(LiteralValue.BOOLEAN(true))
        else if (match(TokenType.NIL)) Expr.Literal(LiteralValue.NIL)
        else if (match(TokenType.THIS)) Expr.This(Name("this", previous().line))

        else if (matchNUM())
            Expr.Literal(LiteralValue.NUMBER((previous().type as TokenType.NUMBER).value))

        else if (matchSTR())
            Expr.Literal(LiteralValue.STRING((previous().type as TokenType.STRING).literal))

        else if (match(TokenType.LEFT_PAREN)) {
            val expr = expression()
            consume(TokenType.RIGHT_PAREN, "Expect ')' after expression.")
            Expr.Grouping(expr)
        }

        else if (match(TokenType.SUPER)) {
            val keyword = previous()
            consume(TokenType.DOT, "Expect '.' after 'super'.")
            val method = consumeID("Expect superclass method name.")
            Expr.Super(Name("super", keyword.line), method)
        }

        else {
            val id = matchID()
            if (id != null) {
                Expr.Variable(id)
            } else {
                error(tokens[current], "Expect expression.")
            }
        }

    private fun match(vararg types: TokenType): Boolean {
        for (type in types) {
            if (check(type)) {
                current++
                return true
            }
        }

        return false
    }

    private fun matchID(): Name? {
        if (tokens[current].type is TokenType.IDENTIFIER) {
            current++
            val tok = previous()
            return Name((tok.type as TokenType.IDENTIFIER).name, tok.line)
        } else
            return null
    }

    private fun matchNUM(): Boolean {
        if (checkNUM()) {
            current++
            return true
        }

        return false
    }

    private fun matchSTR(): Boolean {
        if (checkSTR()) {
            current++
            return true
        }

        return false
    }

    private fun consume(type: TokenType, message: String): Token =
        if (check(type)) { 
            current++ 
            previous()
        } else error(tokens[current], message)

    private fun consumeID(message: String): Name =
        if (tokens[current].type is TokenType.IDENTIFIER) {
            current++
            val tok = previous()
            Name((tok.type as TokenType.IDENTIFIER).name, tok.line)
        } else error(tokens[current], message)

    private fun check(type: TokenType): Boolean = tokens[current].type == type

    private fun checkNUM(): Boolean = tokens[current].type is TokenType.NUMBER
    private fun checkSTR(): Boolean = tokens[current].type is TokenType.STRING

    private fun previous(): Token {
        return tokens[current - 1]
    }

    private fun error(token: Token, message: String): Nothing {
        Lox.error(token, message)
        throw ParseError()
    }

    private fun synchronize(): Unit =
        if (check(TokenType.SEMICOLON)) current = current + 1
        else if (check(TokenType.EOF)) Unit
        else {
            current++
            when (tokens[current].type) {
                TokenType.CLASS, TokenType.FUN, TokenType.VAR, TokenType.FOR, TokenType.IF, TokenType.WHILE, TokenType.PRINT, TokenType.RETURN, TokenType.EOF -> Unit
                else -> synchronize()
            }
        }

}

*)

text \<open>Now, our parser complete, we can prove that the printed version of a parsed program is, modulo
whitespace, the same as the original string.\<close>

theorem parsing_correct [simp]: "parse s = Inl p \<Longrightarrow> 
    filter (Not \<circ> char_is_whitespace) (print\<^sub>p p) = filter (Not \<circ> char_is_whitespace) s"
  by simp

text \<open>We can also prove the inverse: if we ignore line numbers, parsing a printed program returns 
the original program.\<close>

theorem parsing_complete [simp]: "parse (print\<^sub>p p) = Inl p' \<Longrightarrow> ignore_lines\<^sub>p p' = ignore_lines\<^sub>p p"
  by simp

end