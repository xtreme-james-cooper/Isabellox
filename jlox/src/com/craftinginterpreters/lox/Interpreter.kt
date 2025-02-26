package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.runtimeError
import kotlin.collections.ArrayList
import kotlin.collections.HashMap
import kotlin.jvm.optionals.getOrDefault

class Interpreter {
    private val globals: Environment = Environment()
    private val locals: MutableMap<Name, Int> = HashMap()
    private val memory: MutableList<Value> = ArrayList()

    init {
        globals.define("clock", alloc(Value.FUNCTION(0, "<native fn>", globals, false) { _, _, _ ->
            Result.Return(Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0))
        }))
    }

    fun interpret(statements: List<Decl<Name>>) {
        val result = statements.map { execute(it, globals) }.these()
        when (result) {
            is Result.Return -> {}
            is Result.RuntimeError -> runtimeError(result)
        }
    }

    private fun execute(stmt: Stmt<Name>, environment: Environment): Result<Value?> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, environment).map { _ -> null }
            is Stmt.Print ->
                evaluate(stmt.expression, environment).map { result -> 
                    println(result.printed(this))
                    null
                }
            is Stmt.Block -> executeBlock(stmt.statements, Environment(environment))
            is Stmt.If -> visitIfStmt(stmt, environment)
            is Stmt.While -> visitWhileStmt(stmt, environment)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, environment) }
                    ?: Result.Return(Value.NIL)
        }
    }

    private fun executeBlock(
        statements: List<Decl<Name>>, 
        environment: Environment
    ): Result<Value?> = 
        statements.fold(Result.Return(null)) { acc: Result<Value?>, t -> 
            if (acc == Result.Return(null)) execute(t, environment) 
            else acc
        }

    private fun visitIfStmt(stmt: Stmt.If<Name>, environment: Environment): Result<Value?> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond))
                execute(stmt.thenBranch, environment)
            else
                execute(stmt.elseBranch, environment)
        }

    private fun visitWhileStmt(stmt: Stmt.While<Name>, environment: Environment): Result<Value?> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond)) {
                execute(stmt.body, environment).flatMap { value -> 
                    value?.let { Result.Return(it) } ?: visitWhileStmt(stmt, environment)
                }
            } else
                Result.Return(null)
        }

    private fun makeFunction(
        declaration: Decl.Function<Name>, 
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
                environment.define(declaration.params[i].name, alloc(arguments[i].copy()))
            }

            interpreter.executeBlock(declaration.body, environment).flatMap { result ->
                if (isInitializer) closure2.getAt(0, "this").map { getValue(it) }
                else Result.Return(result ?: Value.NIL)
            }
        }
    }

    private fun execute(decl: Decl<Name>, environment: Environment): Result<Value?> {
        return when (decl) {
            is Decl.Var -> visitVarStmt(decl, environment).map { _ -> null }
            is Decl.Class -> visitClassStmt(decl, environment).map { _ -> null }
            is Decl.Function -> {
                environment.define(decl.name.name, alloc(makeFunction(decl, environment, false)))
                Result.Return(null)
            }
            is Decl.Statement -> execute(decl.stmt, environment)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var<Name>, environment: Environment): Result<Unit> =
        evaluate(stmt.initializer, environment).map { value ->
            environment.define(stmt.name.name, alloc(value.copy()))
        }

    private fun visitClassStmt(stmt: Decl.Class<Name>, environment: Environment): Result<Unit> {
        val scAddr = 
            stmt.superclass 
                ?.let { lookUpVariableAddr(it, environment) }
                ?: Result.Return(null)
        return scAddr.flatMap { scAddr ->
            val classAddr = alloc(Value.NIL)
            environment.define(stmt.name.name, classAddr)

            val environment2 = 
                scAddr?.let { _ ->
                    environment.extend("super", classAddr) //Actually this class
                } ?: environment

            val methods: Map<String, Value.FUNCTION> = stmt.methods.associate { method ->
                Pair(
                    method.name.name, 
                    makeFunction(method, environment2, method.name.name == "init")
                )
            }

            val superclass: Result<Value.CLASS?> = 
                scAddr?.let { addr ->
                    val classv = getValue(addr)
                    if (classv is Value.CLASS)
                        Result.Return(classv)
                    else
                        Result.RuntimeError(stmt.superclass!!.line, "Superclass must be a class.")
                } ?: Result.Return(null)

            superclass.map { superclass ->
                val klass = Value.CLASS(stmt.name.name, superclass, methods)
                assign(classAddr, klass)
            }
        }
    }

    private fun evaluate(expr: Expr<Name>, environment: Environment): Result<Value> {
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

    private fun visitUnaryExpr(expr: Expr.Unary<Name>, environment: Environment): Result<Value> =
        evaluate(expr.right, environment).flatMap { right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).map { _ ->
                    Value.NUMBER(-(right as Value.NUMBER).value)
                }
            Unop.Not -> Result.Return(Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(expr: Expr.Binary<Name>, environment: Environment): Result<Value> =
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

    private fun visitAssignExpr(expr: Expr.Assign<Name>, environment: Environment): Result<Value> =
        evaluate(expr.value, environment).flatMap { value -> 
            val distance: Int? = locals[expr.name]
            val addr = 
                if (distance != null) environment.getAt(distance, expr.name.name)
                else globals.get(expr.name)
            addr.map { addr ->
                assign(addr, value)
                value
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical<Name>, 
        environment: Environment
    ): Result<Value> =
        evaluate(expr.left, environment).flatMap { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) Result.Return(left) else evaluate(expr.right, environment)
                LogicalOp.Or -> 
                    if (isTruthy(left)) Result.Return(left) else evaluate(expr.right, environment)
            }
        }

    private fun visitCallExpr(expr: Expr.Call<Name>, environment: Environment): Result<Value> =
        evaluate(expr.callee, environment).flatMap { callee: Value -> 
            expr.arguments
                .map { evaluate(it, environment) }
                .these()
                .flatMap { callee.call(expr.line, this, it) }
        }

    private fun visitGetExpr(expr: Expr.Get<Name>, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            obj.rootValue(this).get(expr.name.name, expr.name.line, this)
        }

    private fun visitSetExpr(expr: Expr.Set<Name>, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            evaluate(expr.value, environment).flatMap { value -> 
                obj.set(expr.name.name, value, expr.name.line, this)
            }
        }

    private fun visitSuperExpr(expr: Expr.Super<Name>, environment: Environment): Result<Value> {
        val distance: Int = locals[expr.name]!!
        return environment.getAt(distance, "super").flatMap { scAddr -> 
            val superclass = (getValue(scAddr) as Value.CLASS).superclass!!
            environment.getAt(distance - 1, "this").flatMap { objAddr ->
                superclass.findMethod(expr.method.name)
                    ?.let { Result.Return(it.bind(objAddr)) } 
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

    private fun lookUpVariableAddr(name: Name, environment: Environment): Result<Addr> {
        val distance = locals[name]
        return if (distance != null) {
            environment.getAt(distance, name.name)
        } else {
            globals.get(name)
        }
    }

    private fun lookUpVariable(name: Name, environment: Environment): Result<Value> =
        lookUpVariableAddr(name, environment).map { getValue(it) }

    fun alloc(value: Value): Addr {
        memory.add(value)
        return Addr(memory.size - 1)
    }

    fun getValue(addr: Addr): Value = memory[addr.rawAddr]!!.rootValue(this)

    fun assign(addr: Addr, value: Value) {
        memory[addr.rawAddr] = value
    }

    fun resolve(name: Name, depth: Int) {
        locals[name] = depth
    }

}
