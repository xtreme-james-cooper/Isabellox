theory Isabellox_00_Introduction
  imports Main
begin

section \<open>Introduction\<close>

text \<open>This paper provides a denotational semantics for Robert Nystrom's Lox language, as presented 
in his book _Crafting Interpreters_ (https://craftinginterpreters.com/). The intended reader is 
someone interested in programming language implementation, understanding the ideas of abstract 
syntax and interpretation, but not necessarily familiar with denotational semantics. Having read 
Nystrom's book is not necessary, although it's quite good and covers all the necessary background; 
so does Benjamin Pierce's excellent _Types and Programming Languages_. The Lox language will be 
taken as given, however, so those who haven't read _Crafting Interpreters_ in full should at least 
skim the language overview (chapter 3, 
https://craftinginterpreters.com/the-lox-language.html) to understand what we will be working with.\<close>

text \<open>The code in the paper is written in the Isabelle proof assistant, which is a descendant of ML;
readers unfamiliar with Isabelle but who know ML, OCaml, or even other functional languages like 
Haskell should have no trouble with the code definitions. It also allows one to define and prove 
theorems about the definitions; all readers are encouraged to read the _statement_ of each theorem 
or lemma and understand what it is stating about the code, but only worry about the details of the 
Isabelle _proof_ if that interests them.\<close>

subsection \<open>Why Lox?\<close>

text \<open>Lox is attractive as a language to define for the same reasons it was useful to Nystrom: it's 
small, not to say minimalistic, so a full definition (or interpreter, or compiler) is not out of 
reach for the interested hobbyist. At the same time, though, it's an existing language that was not 
designed purely for mathematical elegance but to show off a number of different language features; 
which means the semantics will have to get down in the weeds at times and can't simply ignore 
awkward constructs by not including them. The ultimate semantic definition is thus short (about TODO 
pages) but is not entirely straightforward.\<close>

subsection \<open>Why Denotational Semantics?\<close>

text \<open>Of the three main approaches to programming language semantics, operational, denotational, and 
axiomatic, the first is far and away the most popular. Its techniques scale well to any number of 
language features (especially concurrency, which the latter two struggle badly with) and much modern
programming language research is done using operational semantics (_Types and Programming 
Languages_, for instance, or any number of Simon Peyton-Jones' papers on Haskell TODO). But as 
theoretical construct, an operational semantics looks a lot like an interpreter, which the book 
already provides; so there's less to be gained there. (Indeed, later in this paper we will build an 
interpreter in Isabelle for testing purposes; with very few exceptions, it looks just like the 
operational semantics in Isabelle would.) Providing an elementary tutorial in denotational demantics 
is not an unserved market (https://archive.org/details/denotationalsema0000schm and 
https://archive.org/details/Hanne_Riis_Nielson_Flemming_Nielson__Semantics_with_Applications), but 
the author thought something shorter than a textbook but larger than a blogpost might be of 
interest, and wanted to try his hand at it. And Lox doesn't have concurrency, so that's not a 
roadblock.\<close>

text \<open>Then, there's simply happenstance: at a critical moment in writing this paper, when the author 
was about to bite the bullet and commit to defining an operational semantics for Lox, he came across 
a paper by Jeremy G. Siek ("Revisiting Elementary Denotational Semantics", 
https://arxiv.org/pdf/1707.03762) which showed how to use denotational semantics in Isabelle 
specifically in a quite simple way. It was too interesting an idea to pass up trying out, and it 
worked well; so denotational semantics it is.\<close>

end