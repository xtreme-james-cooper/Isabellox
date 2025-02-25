package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.error
import java.util.*

class Resolver(private val interpreter: Interpreter) {

    public enum class FunctionType {
        FUNCTION,
        INITIALIZER,
        METHOD
    }

    private enum class ClassType {
        CLASS,
        SUBCLASS
    }

    private val scopes = Stack<MutableMap<String, Boolean>>()
    private var currentClass: Optional<ClassType> = Optional.empty()

    private fun resolve(stmt: Stmt, currentFunction: Optional<FunctionType>) {
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, currentFunction)
            is Stmt.While -> visitWhileStmt(stmt, currentFunction)
            is Stmt.Block -> withNewScope { resolve(stmt.statements, currentFunction) }
            is Stmt.Expression -> resolve(stmt.expression)
            is Stmt.Print -> resolve(stmt.expression)
            is Stmt.Return -> visitReturnStmt(stmt, currentFunction)
        }
    }

    private fun visitIfStmt(stmt: Stmt.If, currentFunction: Optional<FunctionType>) {
        resolve(stmt.condition)
        resolve(stmt.thenBranch, currentFunction)
        resolve(stmt.elseBranch, currentFunction)
    }

    private fun visitReturnStmt(stmt: Stmt.Return, currentFunction: Optional<FunctionType>) {
        if (currentFunction.isPresent()) {
            if (currentFunction.get() == FunctionType.INITIALIZER && stmt.value.isPresent) {
                error("'return'", stmt.line, "Can't return a value from an initializer.")
            } else {
                stmt.value.map { resolve(it) }
            }
        } else {
            error("'return'", stmt.line, "Can't return from top-level code.")
        }
    }

    private fun visitWhileStmt(stmt: Stmt.While, currentFunction: Optional<FunctionType>) {
        resolve(stmt.condition)
        resolve(stmt.body, currentFunction)
    }

    private fun visitClassStmt(stmt: Decl.Class) {
        val enclosingClass = currentClass
        currentClass = Optional.of(ClassType.CLASS)

        declare(stmt.name, stmt.line)
        define(stmt.name)

        if (stmt.superclass.isPresent && stmt.name == stmt.superclass.get().name) {
            error(
                "'${stmt.superclass.get().name}'",
                stmt.superclass.get().line,
                "A class can't inherit from itself."
            )
        }

        if (stmt.superclass.isPresent) {
            currentClass = Optional.of(ClassType.SUBCLASS)
            resolve(stmt.superclass.get())
        }

        (if (stmt.superclass.isPresent) withNewScope else withoutScope) {
            if (stmt.superclass.isPresent) {
                scopes.peek()["super"] = true
            }
            withNewScope {
                scopes.peek()["this"] = true

                stmt.methods.forEach {
                    val declaration = if (it.name == "init") {
                        FunctionType.INITIALIZER
                    } else {
                        FunctionType.METHOD
                    }
                    resolveFunction(it, declaration)
                }
            }
        }

        currentClass = enclosingClass
    }

    private fun resolveFunction(
        function: Decl.Function, 
        type: FunctionType
    ) {
        val currentFunction = Optional.of(type)

        withNewScope {
            for (param in function.params) {
                declare(param.name, param.line)
                define(param.name)
            }
            resolve(function.body, currentFunction)
        }
    }

    fun resolve(statements: List<Decl>, currentFunction: Optional<FunctionType>) = 
        statements.forEach { resolve(it, currentFunction) }

    private fun resolve(decl: Decl, currentFunction: Optional<FunctionType>) {
        when (decl) {
            is Decl.Class -> visitClassStmt(decl)
            is Decl.Var -> visitVarStmt(decl)
            is Decl.Function -> visitFunctionStmt(decl)
            is Decl.Statement -> resolve(decl.stmt, currentFunction)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var) {
        declare(stmt.name, stmt.line)
        resolve(stmt.initializer)
        define(stmt.name)
    }

    private fun visitFunctionStmt(stmt: Decl.Function) {
        declare(stmt.name, stmt.line)
        define(stmt.name)

        resolveFunction(stmt, FunctionType.FUNCTION)
    }

    private fun resolve(expr: Expr) {
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr)
            is Expr.Get -> resolve(expr.obj)
            is Expr.Set -> visitSetExpr(expr)
            is Expr.This -> visitThisExpr(expr)
            is Expr.Super -> visitSuperExpr(expr)
            is Expr.Assign -> visitAssignExpr(expr)
            is Expr.Binary -> visitBinaryExpr(expr)
            is Expr.Call -> visitCallExpr(expr)
            is Expr.Grouping -> resolve(expr.expression)
            is Expr.Literal -> {}
            is Expr.Logical -> visitLogicalExpr(expr)
            is Expr.Unary -> resolve(expr.right)
        }
    }

    private fun visitVariableExpr(expr: Expr.Variable) {
        if (!scopes.isEmpty() && scopes.peek()[expr.name] == false) {
            error("'${expr.name}'", expr.line, "Can't read local variable in its own initializer.")
        }

        resolveLocal(expr, expr.name)
    }

    private fun visitAssignExpr(expr: Expr.Assign) {
        resolve(expr.value)
        resolveLocal(expr, expr.name)
    }

    private fun visitBinaryExpr(expr: Expr.Binary) {
        resolve(expr.left)
        resolve(expr.right)
    }

    private fun visitCallExpr(expr: Expr.Call) {
        resolve(expr.callee)
        expr.arguments.map { resolve(it) }
    }

    private fun visitLogicalExpr(expr: Expr.Logical) {
        resolve(expr.left)
        resolve(expr.right)
    }

    private fun visitSetExpr(expr: Expr.Set) {
        resolve(expr.value)
        resolve(expr.obj)
    }

    private fun visitThisExpr(expr: Expr.This) {
        if (currentClass.isPresent()) {
            resolveLocal(expr, "this")
        } else {
            error("'this'", expr.line, "Can't use 'this' outside of a class.")
        }
    }

    private fun visitSuperExpr(expr: Expr.Super) {
        if (currentClass.isPresent()) {
            if (currentClass.get() != ClassType.SUBCLASS) {
                error("'super'", expr.line, "Can't use 'super' in a class with no superclass.")
            } else {
                resolveLocal(expr, "super")
            }
        } else {
            error("'super'", expr.line, "Can't use 'super' outside of a class.")
        } 
    }

    private val withNewScope : (() -> Unit) -> Unit = { action ->
        scopes.push(HashMap<String, Boolean>())
        action()
        scopes.pop()
    }

    private val withoutScope : (() -> Unit) -> Unit = { action ->
        action()
    }

    private fun declare(name: Token) = declare(name.lexeme, name.line)

    private fun declare(name: String, line: Int) {
        if (scopes.isEmpty()) return

        val scope: MutableMap<String, Boolean> = scopes.peek()
        if (scope.containsKey(name)) {
            error("'${name}'", line, "Already a variable with this name in this scope.")
        }
        scope[name] = false
    }

    private fun define(name: Token) = define(name.lexeme)

    private fun define(name: String) = if (!scopes.isEmpty()) scopes.peek()[name] = true else Unit

    private fun resolveLocal(expr: Expr, name: String) {
        for (i in scopes.indices.reversed()) {
            if (scopes[i].containsKey(name)) {
                interpreter.resolve(expr, scopes.size - 1 - i)
                return
            }
        }
    }

}
