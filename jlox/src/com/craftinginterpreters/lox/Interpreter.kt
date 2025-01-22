package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.runtimeError
import java.util.*
import kotlin.collections.ArrayList
import kotlin.collections.HashMap
import kotlin.jvm.optionals.getOrDefault

class Interpreter {
    private val globals: Environment = Environment()
    private val locals: MutableMap<Expr, Int> = HashMap()
    private var environment = globals

    init {
        globals.define("clock", Value.FUNCTION(0, "<native fn>", environment, false) { _ ->
            { _, _ ->
                Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0)
            }
        })
    }

    fun interpret(statements: List<Decl>) {
        try {
            statements.forEach { execute(it) }
        } catch (error: RuntimeError) {
            runtimeError(error)
        }
    }

    private fun execute(stmt: Stmt) {
        when (stmt) {
            is Stmt.Expression -> evaluate(stmt.expression)
            is Stmt.Print -> println(evaluate(stmt.expression).toString())
            is Stmt.Block -> executeBlock(stmt.statements, Environment(environment))
            is Stmt.If -> visitIfStmt(stmt)
            is Stmt.While -> visitWhileStmt(stmt)
            is Stmt.Return -> throw Return(stmt.value.map { evaluate(it) }.getOrDefault(Value.NIL))
        }
    }

    private fun executeBlock(
        statements: List<Decl>,
        environment: Environment
    ) {
        val previous = this.environment
        try {
            this.environment = environment

            statements.forEach { execute(it) }
        } finally {
            this.environment = previous
        }
    }

    private fun visitIfStmt(stmt: Stmt.If) {
        if (isTruthy(evaluate(stmt.condition))) {
            execute(stmt.thenBranch)
        } else if (stmt.elseBranch.isPresent) {
            execute(stmt.elseBranch.get())
        }
    }

    private fun visitWhileStmt(stmt: Stmt.While) {
        while (isTruthy(evaluate(stmt.condition))) {
            execute(stmt.body)
        }
    }

    private fun makeFunction(declaration: Decl.Function, closure: Environment, isInitializer: Boolean): Value.FUNCTION {
        return Value.FUNCTION(
            declaration.params.size,
            "<fn ${declaration.name.lexeme}>",
            closure,
            isInitializer
        ) { closure2 -> { interpreter, arguments ->
            val environment = Environment(closure2)
            for (i in 0..<declaration.params.size) {
                environment.define(declaration.params[i].lexeme, arguments[i])
            }

            try {
                interpreter.executeBlock(declaration.body, environment)
                if (isInitializer) closure2.getAt(0, "this")
                else Value.NIL
            } catch (returnValue: Return) {
                if (isInitializer) closure2.getAt(0, "this")
                else returnValue.value
            }
        }}
    }

    private fun execute(decl: Decl) {
        when (decl) {
            is Decl.Var -> visitVarStmt(decl)
            is Decl.Class -> visitClassStmt(decl)
            is Decl.Function -> environment.define(decl.name.lexeme, makeFunction(decl, environment, false))
            is Decl.Statement -> execute(decl.stmt)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var) {
        val value = stmt.initializer.map { evaluate(it) }.getOrDefault(Value.NIL)
        environment.define(stmt.name.lexeme, value)
    }

    private fun visitClassStmt(stmt: Decl.Class) {
        var superclass: Optional<Value.CLASS> = Optional.empty()
        if (stmt.superclass.isPresent) {
            val classv = evaluate(stmt.superclass.get())
            if (classv is Value.CLASS) {
                superclass = Optional.of(classv)
            } else {
                throw RuntimeError(stmt.superclass.get().name, "Superclass must be a class.")
            }
        }

        environment.define(stmt.name.lexeme, Value.NIL)

        if (superclass.isPresent) {
            environment = Environment(environment)
            environment.define("super", superclass.get())
        }

        val methods: MutableMap<String, Value.FUNCTION> = HashMap()
        for (method in stmt.methods) {
            val function: Value.FUNCTION = makeFunction(method, environment, method.name.lexeme == "init")
            methods[method.name.lexeme] = function
        }

        val klass = Value.CLASS(stmt.name.lexeme, superclass, methods)

        if (superclass.isPresent) {
            environment = environment.enclosing.get()
        }
        environment.assign(stmt.name, klass)
    }

    private fun evaluate(expr: Expr): Value {
        return when (expr) {
            is Expr.Literal -> expr.value
            is Expr.Grouping -> evaluate(expr.expression)
            is Expr.Unary -> visitUnaryExpr(expr)
            is Expr.Binary -> visitBinaryExpr(expr)
            is Expr.Variable -> lookUpVariable(expr.name, expr)
            is Expr.Assign -> visitAssignExpr(expr)
            is Expr.Logical -> visitLogicalExpr(expr)
            is Expr.Call -> visitCallExpr(expr)
            is Expr.Get -> visitGetExpr(expr)
            is Expr.Set -> visitSetExpr(expr)
            is Expr.This -> lookUpVariable(expr.keyword, expr)
            is Expr.Super -> visitSuperExpr(expr)
        }
    }

    private fun visitUnaryExpr(expr: Expr.Unary): Value {
        val right = evaluate(expr.right)

        return when (expr.operator.type) {
            TokenType.MINUS -> {
                checkNumberOperand(expr.operator, right)
                Value.NUMBER(-(right as Value.NUMBER).value)
            }
            TokenType.BANG -> Value.BOOLEAN(!isTruthy(right))
            else -> Value.NIL // Unreachable.
        }
    }

    private fun visitBinaryExpr(expr: Expr.Binary): Value {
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
            TokenType.BANG_EQUAL -> Value.BOOLEAN(left != right)
            TokenType.EQUAL_EQUAL -> Value.BOOLEAN(left == right)
            else -> Value.NIL // Unreachable.
        }
    }

    private fun visitAssignExpr(expr: Expr.Assign): Value {
        val value = evaluate(expr.value)

        val distance = locals[expr]
        if (distance != null) {
            environment.assignAt(distance, expr.name, value)
        } else {
            globals.assign(expr.name, value)
        }

        return value
    }

    private fun visitLogicalExpr(expr: Expr.Logical): Value {
        val left: Value = evaluate(expr.left)

        if (expr.operator.type == TokenType.OR) {
            if (isTruthy(left)) return left
        } else {
            if (!isTruthy(left)) return left
        }

        return evaluate(expr.right)
    }

    private fun visitCallExpr(expr: Expr.Call): Value {
        val callee: Value = evaluate(expr.callee)

        val arguments: MutableList<Value> = ArrayList()
        for (argument in expr.arguments) {
            arguments.add(evaluate(argument))
        }

        if (callee !is LoxCallable) {
            throw RuntimeError(expr.paren, "Can only call functions and classes.")
        }

        if (arguments.size != callee.arity) {
            throw RuntimeError(expr.paren, "Expected ${callee.arity} arguments but got ${arguments.size}.")
        }
        return callee.call(this, arguments)
    }

    private fun visitGetExpr(expr: Expr.Get): Value {
        val obj = evaluate(expr.obj)
        if (obj is Value.INSTANCE) {
            return obj.get(expr.name)
        } else {
            throw RuntimeError(expr.name, "Only instances have properties.")
        }
    }

    private fun visitSetExpr(expr: Expr.Set): Value {
        val obj = evaluate(expr.obj)
        if (obj !is Value.INSTANCE) throw RuntimeError(expr.name, "Only instances have fields.")

        val value: Value = evaluate(expr.value)
        obj.set(expr.name, value)
        return value
    }

    private fun visitSuperExpr(expr: Expr.Super): Value {
        val distance = locals[expr]!!
        val superclass = environment.getAt(distance, "super") as Value.CLASS
        val obj = environment.getAt(distance - 1, "this") as Value.INSTANCE

        val method = superclass.findMethod(expr.method.lexeme) ?:
            throw RuntimeError(expr.method, "Undefined property '${expr.method.lexeme}'.")
        return method.bind(obj)
    }

    private fun isTruthy(obj: Value): Boolean {
        if (obj == Value.NIL) return false
        if (obj is Value.BOOLEAN) return obj.value
        return true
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

    private fun lookUpVariable(name: Token, expr: Expr): Value {
        val distance = locals[expr]
        return if (distance != null) {
            environment.getAt(distance, name.lexeme)
        } else {
            globals.get(name)
        }
    }

    fun resolve(expr: Expr, depth: Int) {
        locals[expr] = depth
    }

}
