package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.runtimeError
import java.util.*
import kotlin.collections.ArrayList
import kotlin.collections.HashMap
import kotlin.jvm.optionals.getOrDefault

class Interpreter {
    private val globals: Environment = Environment()
    private val locals: MutableMap<Name, Int> = HashMap()

    init {
        globals.define("clock", Value.FUNCTION(0, "<native fn>", globals, false) { _, _, _ ->
            Result.Return(Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0))
        })
    }

    fun interpret(statements: List<Decl>) {
        val result = statements.map { execute(it, globals) }.these()
        when (result) {
            is Result.Return -> {}
            is Result.RuntimeError -> runtimeError(result)
        }
    }

    private fun execute(stmt: Stmt, environment: Environment): Result<Optional<Value>> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, environment).map { _ -> Optional.empty() }
            is Stmt.Print ->
                evaluate(stmt.expression, environment).map { result -> 
                    println(result.toString())
                    Optional.empty()
                }
            is Stmt.Block -> executeBlock(stmt.statements, Environment(environment))
            is Stmt.If -> visitIfStmt(stmt, environment)
            is Stmt.While -> visitWhileStmt(stmt, environment)
            is Stmt.Return -> 
                stmt.value.map { evaluate(it, environment) }
                    .these()
                    .map { it.getOrDefault(Value.NIL) }
                    .map { Optional.of(it) }
        }
    }

    private fun executeBlock(
        statements: List<Decl>, 
        environment: Environment
    ): Result<Optional<Value>> = 
        statements.fold(Result.Return(Optional.empty())) { acc, t -> 
            if (acc is Result.Return && !acc.value.isPresent()) execute(t, environment) 
            else acc
        }

    private fun visitIfStmt(stmt: Stmt.If, environment: Environment): Result<Optional<Value>> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond))
                execute(stmt.thenBranch, environment)
            else
                execute(stmt.elseBranch, environment)
        }

    private fun visitWhileStmt(stmt: Stmt.While, environment: Environment): Result<Optional<Value>> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond)) {
                execute(stmt.body, environment).flatMap { value: Optional<Value> -> 
                    if (value.isPresent) Result.Return(value)
                    else visitWhileStmt(stmt, environment)
                }
            } else
                Result.Return(Optional.empty())
        }

    private fun makeFunction(
        declaration: Decl.Function, 
        closure: Environment, 
        isInitializer: Boolean
    ): Value.FUNCTION {
        return Value.FUNCTION(
            declaration.params.size,
            "<fn ${declaration.name.name}>",
            closure,
            isInitializer
        ) { closure2, interpreter, arguments ->
            val environment = Environment(closure2)
            for (i in 0..<declaration.params.size) {
                environment.define(declaration.params[i].name, arguments[i])
            }

            interpreter.executeBlock(declaration.body, environment).flatMap { result ->
                if (isInitializer) closure2.getAt(0, "this")
                else Result.Return(result.orElse(Value.NIL))
            }
        }
    }

    private fun execute(decl: Decl, environment: Environment): Result<Optional<Value>> {
        return when (decl) {
            is Decl.Var -> visitVarStmt(decl, environment).map { _ -> Optional.empty() }
            is Decl.Class -> visitClassStmt(decl, environment).map { _ -> Optional.empty() }
            is Decl.Function -> {
                environment.define(decl.name.name, makeFunction(decl, environment, false))
                Result.Return(Optional.empty())
            }
            is Decl.Statement -> execute(decl.stmt, environment)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var, environment: Environment): Result<Unit> =
        evaluate(stmt.initializer, environment).map { environment.define(stmt.name.name, it) }

    private fun visitClassStmt(stmt: Decl.Class, environment: Environment): Result<Unit> =
        stmt.superclass
            .map { superclass ->
                lookUpVariable(superclass, environment).flatMap { classv -> 
                    if (classv is Value.CLASS)
                        Result.Return(classv)
                    else
                        Result.RuntimeError(superclass.line, "Superclass must be a class.")
                }
            }
            .these()
            .flatMap { superclass ->
                environment.define(stmt.name.name, Value.NIL)

                val environment2 = 
                    superclass.map { environment.extend("super", it) }.getOrDefault(environment)

                val methods: Map<String, Value.FUNCTION> = stmt.methods.associate { method ->
                    Pair(
                        method.name.name, 
                        makeFunction(method, environment2, method.name.name == "init")
                    )
                }

                val klass = Value.CLASS(stmt.name.name, superclass, methods)

                environment.assign(stmt.name, klass)
            }

    private fun evaluate(expr: Expr, environment: Environment): Result<Value> {
        return when (expr) {
            is Expr.Literal -> Result.Return(Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, environment)
            is Expr.Unary -> visitUnaryExpr(expr, environment)
            is Expr.Binary -> visitBinaryExpr(expr, environment)
            is Expr.Variable -> lookUpVariable(expr.name, environment)
            is Expr.Assign -> visitAssignExpr(expr, environment)
            is Expr.Logical -> visitLogicalExpr(expr, environment)
            is Expr.Call -> visitCallExpr(expr, environment)
            is Expr.Get -> visitGetExpr(expr, environment)
            is Expr.Set -> visitSetExpr(expr, environment)
            is Expr.This -> lookUpVariable(expr.name, environment)
            is Expr.Super -> visitSuperExpr(expr, environment)
        }
    }

    private fun visitUnaryExpr(expr: Expr.Unary, environment: Environment): Result<Value> =
        evaluate(expr.right, environment).flatMap { right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).map { _ ->
                    Value.NUMBER(-(right as Value.NUMBER).value)
                }
            Unop.Not -> Result.Return(Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(expr: Expr.Binary, environment: Environment): Result<Value> =
        evaluate(expr.left, environment).flatMap { left -> 
            evaluate(expr.right, environment).flatMap { right ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        Result.Return(Value.NUMBER(left.value + right.value))
                    else if (left is Value.STRING && right is Value.STRING)
                        Result.Return(Value.STRING(left.value + right.value))
                    else 
                        Result.RuntimeError(expr.line, "Operands must be two numbers or two strings.")
                Binop.Minus ->
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.NUMBER((left as Value.NUMBER).value - (right as Value.NUMBER).value)
                    }
                Binop.Div ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.NUMBER((left as Value.NUMBER).value / (right as Value.NUMBER).value)
                    }
                Binop.Times ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.NUMBER((left as Value.NUMBER).value * (right as Value.NUMBER).value)
                    }
                Binop.GT ->
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((left as Value.NUMBER).value > (right as Value.NUMBER).value)
                    }
                Binop.GTE ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.BOOLEAN((left as Value.NUMBER).value >= (right as Value.NUMBER).value)
                    }
                Binop.LT -> 
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((right as Value.NUMBER).value > (left as Value.NUMBER).value)
                    }
                Binop.LTE -> 
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((left as Value.NUMBER).value <= (right as Value.NUMBER).value)
                    }
                Binop.Neq -> Result.Return(Value.BOOLEAN(left != right))
                Binop.Eq -> Result.Return(Value.BOOLEAN(left == right))
                }
            }
        }

    private fun visitAssignExpr(expr: Expr.Assign, environment: Environment): Result<Value> =
        evaluate(expr.value, environment).flatMap { value -> 
            val distance: Int? = locals[expr.name]
            if (distance != null)
                environment.assignAt(distance, expr.name.name, value).map { _ -> value }
            else
                globals.assign(expr.name, value).map { _ -> value }
        }

    private fun visitLogicalExpr(expr: Expr.Logical, environment: Environment): Result<Value> =
        evaluate(expr.left, environment).flatMap { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) Result.Return(left) else evaluate(expr.right, environment)
                LogicalOp.Or -> 
                    if (isTruthy(left)) Result.Return(left) else evaluate(expr.right, environment)
            }
        }

    private fun visitCallExpr(expr: Expr.Call, environment: Environment): Result<Value> =
        evaluate(expr.callee, environment).flatMap { callee: Value -> 
            expr.arguments
                .map { evaluate(it, environment) }
                .these()
                .flatMap { callee.call(expr.line, this, it) }
        }

    private fun visitGetExpr(expr: Expr.Get, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            if (obj is Value.INSTANCE)
                obj.get(expr.name.name, expr.name.line)
            else
                Result.RuntimeError(expr.name.line, "Only instances have properties.")
        }

    private fun visitSetExpr(expr: Expr.Set, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            if (obj !is Value.INSTANCE)
                Result.RuntimeError(expr.name.line, "Only instances have fields.")
            else
                evaluate(expr.value, environment).map { value -> 
                    obj.set(expr.name.name, value)
                    value
                }
        }

    private fun visitSuperExpr(expr: Expr.Super, environment: Environment): Result<Value> {
        val distance: Int = locals[expr.name]!!
        return environment.getAt(distance, "super").flatMap { sc -> 
            val superclass = sc as Value.CLASS
            environment.getAt(distance - 1, "this").flatMap { oj ->
                val obj = oj as Value.INSTANCE
                superclass.findMethod(expr.method.name)
                    ?.let { Result.Return(it.bind(obj)) } 
                    ?: Result.RuntimeError(
                        expr.method.line, 
                        "Undefined property '${expr.method.name}'."
                    )
            }
        }  
    }

    private fun isTruthy(obj: Value): Boolean =
        obj != Value.NIL && (obj !is Value.BOOLEAN || obj.value)

    private fun checkNumberOperand(line: Int, operand: Value): Result<Unit> =
        if (operand !is Value.NUMBER) Result.RuntimeError(line, "Operand must be a number.")
        else Result.Return(Unit)

    private fun checkNumberOperands(line: Int, left: Value, right: Value): Result<Unit> =
        if (left !is Value.NUMBER || right !is Value.NUMBER)
            Result.RuntimeError(line, "Operands must be numbers.")
        else Result.Return(Unit)

    private fun lookUpVariable(
        name: Name, 
        environment: Environment
    ): Result<Value> {
        val distance = locals[name]
        return if (distance != null) {
            environment.getAt(distance, name.name)
        } else {
            globals.get(name)
        }
    }

    fun resolve(name: Name, depth: Int) {
        locals[name] = depth
    }

}
