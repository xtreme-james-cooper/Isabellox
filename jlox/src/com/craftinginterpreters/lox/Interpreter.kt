package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.runtimeError
import java.util.*
import kotlin.collections.ArrayList
import kotlin.collections.HashMap
import kotlin.jvm.optionals.getOrDefault

class Interpreter {
    private val globals: Environment = Environment()
    private val locals: MutableMap<Expr, Int> = HashMap()

    init {
        globals.define("clock", Value.FUNCTION(0, "<native fn>", globals, false) { _ ->
            { _, _ ->
                Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0)
            }
        })
    }

    fun interpret(statements: List<Decl>) {
        try {
            statements.forEach { execute(it, globals) }
        } catch (error: RuntimeError) {
            runtimeError(error)
        }
    }

    private fun execute(stmt: Stmt, environment: Environment) {
        when (stmt) {
            is Stmt.Expression -> evaluate(stmt.expression, environment)
            is Stmt.Print -> println(evaluate(stmt.expression, environment).toString())
            is Stmt.Block -> executeBlock(stmt.statements, Environment(environment))
            is Stmt.If -> visitIfStmt(stmt, environment)
            is Stmt.While -> visitWhileStmt(stmt, environment)
            is Stmt.Return -> throw Return(stmt.value.map { evaluate(it, environment) }.getOrDefault(Value.NIL))
        }
    }

    private fun executeBlock(statements: List<Decl>, environment: Environment) {
        statements.forEach { execute(it, environment) }
    }

    private fun visitIfStmt(stmt: Stmt.If, environment: Environment) {
        if (isTruthy(evaluate(stmt.condition, environment))) {
            execute(stmt.thenBranch, environment)
        } else if (stmt.elseBranch.isPresent) {
            execute(stmt.elseBranch.get(), environment)
        }
    }

    private fun visitWhileStmt(stmt: Stmt.While, environment: Environment) {
        while (isTruthy(evaluate(stmt.condition, environment))) {
            execute(stmt.body, environment)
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

    private fun execute(decl: Decl, environment: Environment) {
        when (decl) {
            is Decl.Var -> visitVarStmt(decl, environment)
            is Decl.Class -> visitClassStmt(decl, environment)
            is Decl.Function -> environment.define(decl.name.lexeme, makeFunction(decl, environment, false))
            is Decl.Statement -> execute(decl.stmt, environment)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var, environment: Environment) {
        val value = stmt.initializer.map { evaluate(it, environment) }.getOrDefault(Value.NIL)
        environment.define(stmt.name.lexeme, value)
    }

    private fun visitClassStmt(stmt: Decl.Class, environment: Environment) {
        var superclass: Optional<Value.CLASS> = Optional.empty()
        if (stmt.superclass.isPresent) {
            val classv = evaluate(stmt.superclass.get(), environment)
            if (classv is Value.CLASS) {
                superclass = Optional.of(classv)
            } else {
                throw RuntimeError(stmt.superclass.get().name, "Superclass must be a class.")
            }
        }

        environment.define(stmt.name.lexeme, Value.NIL)

        val environment2 = superclass.map { environment.extend("super", it) }.getOrDefault(environment)

        val methods: MutableMap<String, Value.FUNCTION> = HashMap()
        for (method in stmt.methods) {
            val function: Value.FUNCTION = makeFunction(method, environment2, method.name.lexeme == "init")
            methods[method.name.lexeme] = function
        }

        val klass = Value.CLASS(stmt.name.lexeme, superclass, methods)

        environment.assign(stmt.name, klass)
    }

    private fun evaluate(expr: Expr, environment: Environment): Value {
        return when (expr) {
            is Expr.Literal -> expr.value
            is Expr.Grouping -> evaluate(expr.expression, environment)
            is Expr.Unary -> visitUnaryExpr(expr, environment)
            is Expr.Binary -> visitBinaryExpr(expr, environment)
            is Expr.Variable -> lookUpVariable(expr.name, expr, environment)
            is Expr.Assign -> visitAssignExpr(expr, environment)
            is Expr.Logical -> visitLogicalExpr(expr, environment)
            is Expr.Call -> visitCallExpr(expr, environment)
            is Expr.Get -> visitGetExpr(expr, environment)
            is Expr.Set -> visitSetExpr(expr, environment)
            is Expr.This -> lookUpVariable(expr.keyword, expr, environment)
            is Expr.Super -> visitSuperExpr(expr, environment)
        }
    }

    private fun visitUnaryExpr(expr: Expr.Unary, environment: Environment): Value {
        val right = evaluate(expr.right, environment)

        return when (expr.operator.type) {
            TokenType.MINUS -> {
                checkNumberOperand(expr.operator, right)
                Value.NUMBER(-(right as Value.NUMBER).value)
            }
            TokenType.BANG -> Value.BOOLEAN(!isTruthy(right))
            else -> Value.NIL // Unreachable.
        }
    }

    private fun visitBinaryExpr(expr: Expr.Binary, environment: Environment): Value {
        val left = evaluate(expr.left, environment)
        val right = evaluate(expr.right, environment)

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

    private fun visitAssignExpr(expr: Expr.Assign, environment: Environment): Value {
        val value = evaluate(expr.value, environment)

        val distance = locals[expr]
        if (distance != null) {
            environment.assignAt(distance, expr.name, value)
        } else {
            globals.assign(expr.name, value)
        }

        return value
    }

    private fun visitLogicalExpr(expr: Expr.Logical, environment: Environment): Value {
        val left: Value = evaluate(expr.left, environment)

        if (expr.operator.type == TokenType.OR) {
            if (isTruthy(left)) return left
        } else {
            if (!isTruthy(left)) return left
        }

        return evaluate(expr.right, environment)
    }

    private fun visitCallExpr(expr: Expr.Call, environment: Environment): Value {
        val callee: Value = evaluate(expr.callee, environment)

        val arguments: MutableList<Value> = ArrayList()
        for (argument in expr.arguments) {
            arguments.add(evaluate(argument, environment))
        }

        if (callee !is LoxCallable) {
            throw RuntimeError(expr.paren, "Can only call functions and classes.")
        }

        if (arguments.size != callee.arity) {
            throw RuntimeError(expr.paren, "Expected ${callee.arity} arguments but got ${arguments.size}.")
        }
        return callee.call(this, arguments)
    }

    private fun visitGetExpr(expr: Expr.Get, environment: Environment): Value {
        val obj = evaluate(expr.obj, environment)
        if (obj is Value.INSTANCE) {
            return obj.get(expr.name)
        } else {
            throw RuntimeError(expr.name, "Only instances have properties.")
        }
    }

    private fun visitSetExpr(expr: Expr.Set, environment: Environment): Value {
        val obj = evaluate(expr.obj, environment)
        if (obj !is Value.INSTANCE) throw RuntimeError(expr.name, "Only instances have fields.")

        val value: Value = evaluate(expr.value, environment)
        obj.set(expr.name, value)
        return value
    }

    private fun visitSuperExpr(expr: Expr.Super, environment: Environment): Value {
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

    private fun lookUpVariable(name: Token, expr: Expr, environment: Environment): Value {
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
