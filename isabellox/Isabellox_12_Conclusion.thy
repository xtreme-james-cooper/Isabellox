theory Isabellox_12_Conclusion
  imports Isabellox_11_FullSemantics
begin

section \<open>Conclusion\<close>

text \<open>We've created a denotational semantics for Lox, and proven it correct with respect to the 
canonical Lox test suite. Lox is a language with many of the features of full languages - this was a 
non-trivial achievement! Nevertheless, there are at least three things missing that a semantics for 
a "real" language would need.\<close>

text \<open>Most importantly, Lox has no real input. A program runs and prints some text to \<open>stdout\<close>, but
the user has no way of changing the data it's computing on short of rewriting the program itself. A
real language would, at the very least have some way of taking text from \<open>stdin\<close>: a built-in 
\<open>getLine()\<close> function, perhaps. But this would complicate the semantics considerably - adding a new
input component to all out denotations, which needs to be passed through each semantic function, 
stored in the input-output maps for Lox functions, etc. Carefully factoring out the semantic state 
utilities like \<open>bind\<^sub>d\<close> or \<open>update_mem\<^sub>\<Sigma>\<close> - as we have indeed done - would alleviate some of the 
complication, but not all. Since Lox, as defined in the book, has no real input, we elected to 
instead avoid the issue entirely.\<close>

text \<open>Adding an input stream would possibly help with another major issue of the semantics: the 
treatment of the \<open>clock()\<close> function. As it stands, we've horribly underspecified its behaviour - it 
simply returns _some_ double. (In fact, because Isabelle is a pure functional language, it always 
returns the _same_ double: it's possible to prove, with our semantics, that 
\<open>var x = clock(); var y = clock(); print (x == y);\<close> always prints \<open>true\<close>.) Feeding a stream of 
"clock ticks" through the denotations would resolve this, although it would make the semantics more
complicated still. Alternately, changing the meaning of a denotation from 
\<open>env \<Rightarrow> value memory \<Rightarrow> 'a state set\<close> to \<open>env \<Rightarrow> value memory \<Rightarrow> 'a state set set\<close>, with the second 
layer of sets indicating nondeterminism, would work perhaps more precisely, but again would deeply 
complicate the semantics. On the other had, it would permit the easy addition of nondeterministic 
extensions to Lox.\<close>

text \<open>Finally, as mentioned back in the semantics chapter, our semantics treats nontermination as 
a sort of failure even worse than a runtime error: nontermination simply has no associated behaviour 
whatsoever, even programs like \<open>while (true) { print 1; }\<close>, that a user would expect to see output 
from. This is acceptable for many programs, including most - all? - Lox programs, because the point 
of a program is usually simply to produce some result, and running forever is a programming error; 
but there are also plenty of real world programs that have some top-level loop perpetually waiting 
for and responding to user input. Denotational semantics has always had trouble with this sort of 
thing; but at least we have the comfort that Lox is already a language unusually ill-suited to 
programming any kind of GUI, so it's unlikely to be an issue in practice.\<close>

text \<open>Despite these issues, I hope this denotational demantics has been useful to you, as a 
tutorial, an example, or just a fun read. Submit any bug reports, textual corrections, or other 
comments to the main repo at TODO.\<close>

subsection \<open>Bibliography\<close>

text \<open>TODO\<close>

end