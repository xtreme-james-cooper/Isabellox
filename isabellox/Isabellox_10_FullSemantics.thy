theory Isabellox_10_FullSemantics
  imports Isabellox_09_Interpreter
begin

subsection \<open>Full Semantics\<close>

text \<open>Putting it all together, we can make a function which, given a program as a raw string, 
returns precisely the outputs to stdout and stderr that Lox would.\<close>

definition lox_denotation :: "string \<Rightarrow> string \<times> string" where
  "lox_denotation s \<equiv> (case parse s of
    Inl p \<Rightarrow> 
      let res_err = resolve\<^sub>p p'
      in let \<omega>s = denote\<^sub>p p'
      in if res_err \<noteq> '''' then ('''', res_err) 
         else if \<omega>s = {} then ('''', ''Failure: nontermination'')
         else (case the_elem \<omega>s of
            SuccessOut s \<Rightarrow> (s, '''')
          | FailureOut s (err, line) \<Rightarrow> (s, runtime_error err line))
  | Inr err \<Rightarrow> ('''', err))"

definition lox_interpreter :: "string \<Rightarrow> string \<times> string" where
  "lox_denotation s \<equiv> (case parse s of
    Inl p \<Rightarrow> 
      let res_err = resolve\<^sub>p p'
      in let \<omega> = interpret\<^sub>p p'
      in if res_err \<noteq> '''' then ('''', res_err) 
         else if \<omega>s = {} then ('''', ''Failure: nontermination'')
         else (case the_elem \<omega>s of
            SuccessOut s \<Rightarrow> (s, '''')
          | FailureOut s (err, line) \<Rightarrow> (s, runtime_error err line))
  | Inr err \<Rightarrow> ('''', err))"

end