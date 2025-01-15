package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.runtimeError

class Interpreter : Expr.Visitor<Value>, Stmt.Visitor<Unit> {
    private var environment = Environment()

    fun interpret(statements: List<Stmt>) {
        try {
            for (statement in statements) {
                execute(statement)
            }
        } catch (error: RuntimeError) {
            runtimeError(error)
        }
    }

    private fun execute(stmt: Stmt) {
        stmt.accept(this)
    }

    override fun visitExpressionStmt(stmt: Stmt.Expression) {
        evaluate(stmt.expression)
    }

    override fun visitPrintStmt(stmt: Stmt.Print) {
        val value = evaluate(stmt.expression)
        println(stringify(value))
    }

    override fun visitBlockStmt(stmt: Stmt.Block) {
        executeBlock(stmt.statements, Environment(environment))
    }

    override fun visitVarStmt(stmt: Stmt.Var) {
        var value: Value = Value.NILV
        if (stmt.initializer != null) {
            value = evaluate(stmt.initializer)
        }

        environment.define(stmt.name.lexeme, value)
    }

    private fun executeBlock(
        statements: List<Stmt>,
        environment: Environment
    ) {
        val previous = this.environment
        try {
            this.environment = environment

            for (statement in statements) {
                execute(statement)
            }
        } finally {
            this.environment = previous
        }
    }

    override fun visitIfStmt(stmt: Stmt.If) {
        if (isTruthy(evaluate(stmt.condition))) {
            execute(stmt.thenBranch)
        } else if (stmt.elseBranch.isPresent) {
            execute(stmt.elseBranch.get())
        }
    }

    override fun visitWhileStmt(stmt: Stmt.While) {
        while (isTruthy(evaluate(stmt.condition))) {
            execute(stmt.body)
        }
    }

    private fun evaluate(expr: Expr): Value {
        return expr.accept(this)
    }

    override fun visitLiteralExpr(expr: Expr.Literal): Value {
        return expr.value
    }

    override fun visitGroupingExpr(expr: Expr.Grouping): Value {
        return evaluate(expr.expression)
    }

    override fun visitUnaryExpr(expr: Expr.Unary): Value {
        val right = evaluate(expr.right)

        return when (expr.operator.type) {
            TokenType.MINUS -> {
                checkNumberOperand(expr.operator, right)
                Value.NUMBER(-(right as Value.NUMBER).value)
            }
            TokenType.BANG -> Value.BOOLEAN(!isTruthy(right))
            else -> Value.NILV // Unreachable.
        }
    }

    override fun visitBinaryExpr(expr: Expr.Binary): Value {
        val left = evaluate(expr.left)
        val right = evaluate(expr.right)

        return when (expr.operator.type) {
            TokenType.PLUS ->
                if (left is Value.NUMBER && right is Value.NUMBER) {
                    Value.NUMBER(left.value + right.value)
                } else if (left is Value.STRING && right is Value.STRING) {
                    Value.STRING(left.value + right.value)
                } else {
                    throw RuntimeError(
                        expr.operator,
                        "Operands must be two numbers or two strings."
                    )
                }
            TokenType.MINUS -> {
                checkNumberOperands(expr.operator, left, right)
                Value.NUMBER((left as Value.NUMBER).value - (right as Value.NUMBER).value)
            }
            TokenType.SLASH -> {
                checkNumberOperands(expr.operator, left, right)
                Value.NUMBER((left as Value.NUMBER).value / (right as Value.NUMBER).value)
            }
            TokenType.STAR -> {
                checkNumberOperands(expr.operator, left, right)
                Value.NUMBER((left as Value.NUMBER).value * (right as Value.NUMBER).value)
            }
            TokenType.GREATER -> {
                checkNumberOperands(expr.operator, left, right)
                Value.BOOLEAN((left as Value.NUMBER).value > (right as Value.NUMBER).value)
            }
            TokenType.GREATER_EQUAL -> {
                checkNumberOperands(expr.operator, left, right)
                Value.BOOLEAN((left as Value.NUMBER).value >= (right as Value.NUMBER).value)
            }
            TokenType.LESS -> {
                checkNumberOperands(expr.operator, left, right)
                Value.BOOLEAN((right as Value.NUMBER).value > (left as Value.NUMBER).value)
            }
            TokenType.LESS_EQUAL -> {
                checkNumberOperands(expr.operator, left, right)
                Value.BOOLEAN((left as Value.NUMBER).value <= (right as Value.NUMBER).value)
            }
            TokenType.BANG_EQUAL -> Value.BOOLEAN(!isEqual(left, right))
            TokenType.EQUAL_EQUAL -> Value.BOOLEAN(isEqual(left, right))
            else -> Value.NILV // Unreachable.
        }
    }

    override fun visitVariableExpr(expr: Expr.Variable): Value {
        return environment.get(expr.name)
    }

    override fun visitAssignExpr(expr: Expr.Assign): Value {
        val value = evaluate(expr.value)
        environment.assign(expr.name, value)
        return value
    }

    override fun visitLogicalExpr(expr: Expr.Logical): Value {
        val left: Value = evaluate(expr.left)

        if (expr.operator.type == TokenType.OR) {
            if (isTruthy(left)) return left
        } else {
            if (!isTruthy(left)) return left
        }

        return evaluate(expr.right)
    }

    private fun isTruthy(obj: Value): Boolean {
        if (obj == Value.NILV) return false
        if (obj is Value.BOOLEAN) return obj.value
        return true
    }

    private fun isEqual(a: Value, b: Value): Boolean {
        if (a == Value.NILV && b == Value.NILV) return true
        if (a == Value.NILV) return false

        return a == b
    }

    private fun checkNumberOperand(operator: Token, operand: Value) {
        if (operand is Value.NUMBER) return
        throw RuntimeError(operator, "Operand must be a number.")
    }

    private fun checkNumberOperands(
        operator: Token,
        left: Value,
        right: Value
    ) {
        if (left is Value.NUMBER && right is Value.NUMBER) return

        throw RuntimeError(operator, "Operands must be numbers.")
    }

    private fun stringify(obj: Value): String {
        if (obj == Value.NILV) return "nil"

        if (obj is Value.NUMBER) {
            var text = obj.toString()
            if (text.endsWith(".0")) {
                text = text.substring(0, text.length - 2)
            }
            return text
        }

        return obj.toString()
    }

}
