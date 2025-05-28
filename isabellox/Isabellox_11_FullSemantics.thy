theory Isabellox_11_FullSemantics
  imports Isabellox_10_Interpreter
begin

subsection \<open>Full Semantics\<close>

text \<open>Putting it all together, we can make a function which, given a program as a raw string, 
returns precisely the outputs to stdout and stderr that Lox would.\<close>

definition lox_denotation :: "string \<rightharpoonup> string \<times> string" where
  "lox_denotation s \<equiv> (case parse s of
    Inl p \<Rightarrow> 
      let res_err = resolve\<^sub>p p
      in if res_err \<noteq> '''' then Some ('''', res_err) 
         else let \<Sigma> = \<lbrakk> p \<rbrakk>\<^sub>p
         in if \<Sigma> = {} then None
            else (case the_elem \<Sigma> of
                Inl s \<Rightarrow> Some (s, '''')
              | Inr (Fail s (err, line)) \<Rightarrow> Some (s, runtime_error err line))
  | Inr err \<Rightarrow> Some ('''', err))"

definition lox_interpreter :: "nat \<Rightarrow> string \<rightharpoonup> string \<times> string" where
  "lox_interpreter k s \<equiv> (case parse s of
    Inl p \<Rightarrow> 
      let res_err = resolve\<^sub>p p
      in if res_err \<noteq> '''' then Some ('''', res_err) 
         else (case interpret\<^sub>p k p of
             Some (Inl s) \<Rightarrow> Some (s, '''')
           | Some (Inr (Fail s (err, line))) \<Rightarrow> Some (s, runtime_error err line)
           | None \<Rightarrow> None)
  | Inr err \<Rightarrow> Some ('''', err))"

text \<open>With the interpreter's correctness with respect to the semantics already proven, our final 
theorem is easy.\<close>

theorem lox_correctness: "lox_interpreter k s = Some \<omega> \<Longrightarrow> lox_denotation s = Some \<omega>"
  by (auto simp add: lox_denotation_def lox_interpreter_def Let_def 
      split: if_splits option.splits sum.splits)

text \<open>The last step is not directly runnable in Isabelle; we need an executable to run the test 
suite against. Since our interpreter is designed to be executable, we extract it to OCaml code, and 
then verify that our interpreter passes all the tests.\<close>

export_code lox_interpreter in OCaml module_name Isabellox

text \<open>From here, we save the OCaml export file - it's in the repository as isabellox.ocaml - and run 
it against the tests using the script from the original Lox repo: \<open>runTests.sh isabellox.ocaml\<close>. You
can run it yourself if you like, and the result should be - the tests indeed all pass! Since the 
interpreter behaves identically to the denotation (on terminating inputs, but the test suite all 
terminates), then this means our semantics are correct with respect to the tests, and we have in 
fact created a semantics for Lox.\<close>

end