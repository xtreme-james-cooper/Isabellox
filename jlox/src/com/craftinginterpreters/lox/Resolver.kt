package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.error
import java.util.*

class Resolver(private val interpreter: Interpreter) {

    private enum class FunctionType {
        NONE,
        FUNCTION,
        INITIALIZER,
        METHOD
    }

    private enum class ClassType {
        NONE,
        CLASS,
        SUBCLASS
    }

    private val scopes = Stack<MutableMap<String, Boolean>>()
    private var currentFunction: FunctionType = FunctionType.NONE
    private var currentClass = ClassType.NONE

    private fun resolve(stmt: Stmt) {
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt)
            is Stmt.While -> visitWhileStmt(stmt)
            is Stmt.Block -> withNewScope { resolve(stmt.statements) }
            is Stmt.Expression -> resolve(stmt.expression)
            is Stmt.Print -> resolve(stmt.expression)
            is Stmt.Return -> visitReturnStmt(stmt)
        }
    }

    private fun visitIfStmt(stmt: Stmt.If) {
        resolve(stmt.condition)
        resolve(stmt.thenBranch)
        resolve(stmt.elseBranch)
    }

    private fun visitReturnStmt(stmt: Stmt.Return) {
        if (currentFunction == FunctionType.NONE) {
            error("'return'", stmt.line, "Can't return from top-level code.")
        } else if (currentFunction == FunctionType.INITIALIZER && stmt.value.isPresent) {
            error("'return'", stmt.line, "Can't return a value from an initializer.")
        }

        stmt.value.map { resolve(it) }
    }

    private fun visitWhileStmt(stmt: Stmt.While) {
        resolve(stmt.condition)
        resolve(stmt.body)
    }

    private fun visitClassStmt(stmt: Decl.Class) {
        val enclosingClass = currentClass
        currentClass = ClassType.CLASS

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
            currentClass = ClassType.SUBCLASS
            resolve(stmt.superclass.get())
        }

        if (stmt.superclass.isPresent) {
            beginScope()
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

        if (stmt.superclass.isPresent) endScope()
        currentClass = enclosingClass
    }

    private fun resolveFunction(function: Decl.Function, type: FunctionType) {
        val enclosingFunction: FunctionType = currentFunction
        currentFunction = type

        withNewScope {
            for (param in function.params) {
                declare(param.name, param.line)
                define(param.name)
            }
            resolve(function.body)
        }
        currentFunction = enclosingFunction
    }

    fun resolve(statements: List<Decl>) = statements.forEach { resolve(it) }

    private fun resolve(decl: Decl) {
        when (decl) {
            is Decl.Class -> visitClassStmt(decl)
            is Decl.Var -> visitVarStmt(decl)
            is Decl.Function -> visitFunctionStmt(decl)
            is Decl.Statement -> resolve(decl.stmt)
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
        if (currentClass == ClassType.NONE) {
            error("'this'", expr.line, "Can't use 'this' outside of a class.")
        } else {
            resolveLocal(expr, "this")
        }
    }

    private fun visitSuperExpr(expr: Expr.Super) {
        if (currentClass == ClassType.NONE) {
            error("'super'", expr.line, "Can't use 'super' outside of a class.")
        } else if (currentClass != ClassType.SUBCLASS) {
            error("'super'", expr.line, "Can't use 'super' in a class with no superclass.")
        }
        resolveLocal(expr, "super")
    }

    private fun withNewScope(action: () -> Unit) {
        scopes.push(HashMap<String, Boolean>())
        action()
        scopes.pop()
    }

    private fun beginScope() {
        scopes.push(HashMap<String, Boolean>())
    }

    private fun endScope() {
        scopes.pop()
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
