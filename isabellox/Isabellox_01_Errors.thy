theory Isabellox_01_Errors
  imports Isabellox_00_FloatingPoint
begin      

section \<open>Error Reporting\<close>

text \<open>We begin the development proper, as is often the case, with something isolated but required 
all over: in our case, error reporting. Lox has three different sources of errors: parsing errors, 
compile-time errors, and runtime errors (although, for reasons explained later, we call the second 
"resolver errors"). We define a datatype for each of these, and functions to turn them into the
appropriate strings.\<close>

datatype identifier = Name (id_name: string) (id_line: nat)

datatype parse_error = 
  UnterminatedString | UnexpectedCharacter | ExpectVariableName | ExpectSemicolonAfterVar

primrec parse_error_message :: "parse_error \<Rightarrow> string" where
  "parse_error_message UnterminatedString = ''Unterminated string.''"
| "parse_error_message UnexpectedCharacter = ''Unexpected character.''"
| "parse_error_message ExpectVariableName = ''Expect variable name.''"
| "parse_error_message ExpectSemicolonAfterVar = ''Expect ';' after variable declaration.''"

definition parse_error :: "nat \<Rightarrow> parse_error \<Rightarrow> string" where
  "parse_error line err = ''[line '' @ nat_to_string line @ ''] Error: '' @ parse_error_message err"

datatype resolver_error = 
  VarInOwnInit | ThisOutOfClass | SuperOutOfClass | SuperNotSubclass | TopLevelReturn 
  | ReturnFromCtor | RedeclareVar | SubclassOfSelf

primrec resolver_error_message :: "resolver_error \<Rightarrow> string" where
  "resolver_error_message VarInOwnInit = ''Can't read local variable in its own initializer.''"
| "resolver_error_message ThisOutOfClass = ''Can't use 'this' outside of a class.''"
| "resolver_error_message SuperOutOfClass = ''Can't use 'super' outside of a class.''"
| "resolver_error_message SuperNotSubclass = ''Can't use 'super' in a class with no superclass.''"
| "resolver_error_message TopLevelReturn = ''Can't return from top-level code.''"
| "resolver_error_message ReturnFromCtor = ''Can't return a value from an initializer.''"
| "resolver_error_message RedeclareVar = ''Already a variable with this name in this scope.''"
| "resolver_error_message SubclassOfSelf = ''A class can't inherit from itself.''"

definition resolver_error :: "resolver_error \<Rightarrow> nat \<Rightarrow> string \<Rightarrow> string" where
  "resolver_error e line x \<equiv> 
    ''[line '' @ nat_to_string line @ ''] Error at '' @ [CHR 39] @ x @ [CHR 39] @ '': '' @ 
      resolver_error_message e @ ''\<newline>''"

datatype runtime_error = 
  SuperclassNotClass | ArityMismatch nat nat | BadAddArgs | BadNumberArgs | BadNumberArg 
  | CallNotFun | UndefinedProp string | PropNotInstance | FieldNotInstance 
  | UndefinedVariable string

primrec runtime_error_message :: "runtime_error \<Rightarrow> string" where
  "runtime_error_message SuperclassNotClass = ''Superclass must be a class.''"
| "runtime_error_message (ArityMismatch p a) = 
    ''Expected '' @ nat_to_string p @ '' arguments but got '' @ nat_to_string a @ ''.''"
| "runtime_error_message BadAddArgs = ''Operands must be two numbers or two strings.''"
| "runtime_error_message BadNumberArgs = ''Operands must be numbers.''"
| "runtime_error_message BadNumberArg = ''Operand must be a number.'' "
| "runtime_error_message CallNotFun = ''Can only call functions and classes.''"
| "runtime_error_message (UndefinedProp x) = ''Undefined property '' @ x @ ''.''"
| "runtime_error_message PropNotInstance = ''Only instances have properties.''"
| "runtime_error_message FieldNotInstance = ''Only instances have fields.''"
| "runtime_error_message (UndefinedVariable x) = 
    ''Undefined variable '' @ [CHR 39] @ x @ [CHR 39] @ ''.''"

definition runtime_error :: "runtime_error \<Rightarrow> nat \<Rightarrow> string" where
  "runtime_error err line \<equiv> 
    runtime_error_message err @ ''\<newline>[line '' @ nat_to_string line @ '']''"

text \<open>While we're talking about I/O, we will introduce the more generalized program output type. 
Since a program can print regular output before it errors, we choose our output to be either a 
successful output string or a pair of an output string and a runtime error.\<close>

datatype "output" = 
  SuccessOut (stdout: string) 
  | FailureOut (stdout: string) (stderr: "runtime_error \<times> nat")

definition empty_output :: "output" where 
  "empty_output \<equiv> SuccessOut ''''"

text \<open>We also have a function to combine outputs, aborting on the leftmost failure.\<close>

fun combine_output :: "output \<Rightarrow> output \<Rightarrow> output" (infixr "\<oplus>" 65) where 
  "SuccessOut s \<oplus> SuccessOut s' = SuccessOut (s @ s')"
| "SuccessOut s \<oplus> FailureOut s' err = FailureOut (s @ s') err"
| "FailureOut s err \<oplus> \<omega> = FailureOut s err"

end