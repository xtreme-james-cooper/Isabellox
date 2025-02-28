package com.craftinginterpreters.lox

class Parser(private val tokens: List<Token>) {
    private class ParseError : RuntimeException()

    private var current = 0

    fun parse(): List<Decl<Name>> = 
        if (check(TokenType.EOF)) listOf() else listOf(declaration()) + parse()

    private fun declaration(): Decl<Name> {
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

    private fun varDeclaration(): Decl<Name> {
        val name = consumeID("Expect variable name.")
        val initializer = 
            if (match(TokenType.EQUAL)) expression() else Expr.Literal(LiteralValue.NIL)

        consume(TokenType.SEMICOLON, "Expect ';' after variable declaration.")
        return Decl.Var(name, initializer)
    }

    private fun function(kind: String): Decl.Function<Name> {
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

    private fun classDeclaration(): Decl<Name> {
        val name = consumeID("Expect class name.")

        val superclass: Name? = 
            if (match(TokenType.LESS)) consumeID("Expect superclass name.")
            else null

        consume(TokenType.LEFT_BRACE, "Expect '{' before class body.")

        val methods: List<Decl.Function<Name>> = methods()

        consume(TokenType.RIGHT_BRACE, "Expect '}' after class body.")

        return Decl.Class(name, superclass, methods)
    }

    private fun methods(): List<Decl.Function<Name>> =
        if (!check(TokenType.RIGHT_BRACE) && !check(TokenType.EOF))
            listOf(function("method")) + methods()
        else
            listOf()

    private fun statement(): Stmt<Name> =
        if (match(TokenType.PRINT)) printStatement()
        else if (match(TokenType.LEFT_BRACE)) Stmt.Block(block())
        else if (match(TokenType.IF)) ifStatement()
        else if (match(TokenType.WHILE)) whileStatement()
        else if (match(TokenType.FOR)) forStatement()
        else if (match(TokenType.RETURN)) returnStatement()
        else expressionStatement()

    private fun printStatement(): Stmt<Name> {
        val value = expression()
        consume(TokenType.SEMICOLON, "Expect ';' after value.")
        return Stmt.Print(value)
    }

    private fun block(): List<Decl<Name>> {
        val statements: List<Decl<Name>> = blockDecls()

        consume(TokenType.RIGHT_BRACE, "Expect '}' after block.")
        return statements
    }

    private fun blockDecls(): List<Decl<Name>> =
        if (!check(TokenType.RIGHT_BRACE) && !check(TokenType.EOF))
            listOf(declaration()) + blockDecls()
        else
            listOf()

    private fun expressionStatement(): Stmt<Name> {
        val expr = expression()
        consume(TokenType.SEMICOLON, "Expect ';' after expression.")
        return Stmt.Expression(expr)
    }

    private fun ifStatement(): Stmt<Name> {
        consume(TokenType.LEFT_PAREN, "Expect '(' after 'if'.")
        val condition = expression()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after if condition.")

        val thenBranch = statement()
        val elseBranch = if (match(TokenType.ELSE)) statement() else Stmt.Block(listOf())

        return Stmt.If(condition, thenBranch, elseBranch)
    }

    private fun whileStatement(): Stmt<Name> {
        consume(TokenType.LEFT_PAREN, "Expect '(' after 'while'.")
        val condition = expression()
        consume(TokenType.RIGHT_PAREN, "Expect ')' after condition.")
        val body = statement()

        return Stmt.While(condition, body)
    }

    private fun forStatement(): Stmt<Name> {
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

        val increment: Expr<Name>? = 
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

    private fun returnStatement(): Stmt<Name> {
        val keyword = previous()
        val value: Expr<Name>? = if (check(TokenType.SEMICOLON)) null else expression()

        consume(TokenType.SEMICOLON, "Expect ';' after return value.")
        return Stmt.Return(keyword.line, value)
    }

    private fun expression(): Expr<Name> {
        return assignment()
    }

    private fun assignment(): Expr<Name> {
        val expr: Expr<Name> = or()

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

    private fun or(): Expr<Name> {
        val expr = and()
        return orp(expr)
    }

    private fun orp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.OR)) {
            val right: Expr<Name> = and()
            orp(Expr.Logical(expr, LogicalOp.Or, right))
        } else {
            expr
        }

    private fun and(): Expr<Name> {
        val expr = equality()
        return andp(expr)
    }

    private fun andp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.AND)) {
            val right = equality()
            andp(Expr.Logical(expr, LogicalOp.And, right))
        } else {
            expr
        }

    private fun equality(): Expr<Name> {
        val expr: Expr<Name> = comparison()
        return equalityp(expr)
    }

    private fun equalityp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.BANG_EQUAL, TokenType.EQUAL_EQUAL)) {
            val operator: Token = previous()
            val right: Expr<Name> = comparison()
            equalityp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun comparison(): Expr<Name> {
        val expr: Expr<Name> = term()
        return comparisonp(expr)
    }

    private fun comparisonp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.GREATER, TokenType.GREATER_EQUAL, TokenType.LESS, TokenType.LESS_EQUAL)) {
            val operator = previous()
            val right: Expr<Name> = term()
            comparisonp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun term(): Expr<Name> {
        val expr: Expr<Name> = factor()
        return termp(expr)
    }

    private fun termp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.MINUS, TokenType.PLUS)) {
            val operator = previous()
            val right: Expr<Name> = factor()
            termp(Expr.Binary(expr, tokenToBinop(operator), operator.line, right))
        } else {
            expr
        }

    private fun factor(): Expr<Name> {
        val expr: Expr<Name> = unary()
        return factorp(expr)
    }

    private fun factorp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.SLASH, TokenType.STAR)) {
            val operator = previous()
            val right: Expr<Name> = unary()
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

    private fun unary(): Expr<Name> =
        if (match(TokenType.BANG)) {
            val right = unary()
            Expr.Unary(Unop.Not, previous().line, right)
        } else if (match(TokenType.MINUS)) {
            val right = unary()
            Expr.Unary(Unop.Neg, previous().line, right)
        } else {
            call()
        }

    private fun call(): Expr<Name> {
        val expr = primary()
        return callp(expr)
    }

    private fun callp(expr: Expr<Name>): Expr<Name> =
        if (match(TokenType.LEFT_PAREN)) {
            val expr2 = finishCall(expr)
            callp(expr2)
        } else if (match(TokenType.DOT)) {
            val name = consumeID("Expect property name after '.'.")
            callp(Expr.Get(expr, name))
        } else {
            expr
        }

    private fun finishCall(callee: Expr<Name>): Expr<Name> {
        val arguments = if (!check(TokenType.RIGHT_PAREN)) finishCallp(0) else listOf()
        val paren = consume(TokenType.RIGHT_PAREN, "Expect ')' after arguments.")
        return Expr.Call(callee, paren.line, arguments)
    }

    private fun finishCallp(size: Int): List<Expr<Name>> =
        if (size >= 255) {
            error(tokens[current], "Can't have more than 255 arguments.")
        } else {
            val expr = expression()
            if (match(TokenType.COMMA)) listOf(expr) + finishCallp(size + 1) else listOf(expr)
        }
    
    private fun primary(): Expr<Name> =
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
