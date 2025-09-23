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
and understand what it is stating about the code, but only worry about the details of the Isabelle 
_proof_ if that interests them. Less important intermediate lemmas are marked as such; only the 
interested reader needs to worry about those either.\<close>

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
axiomatic, the first is far and away the most popular. Its techniques scale well to quite a number 
of language features (especially concurrency, which the latter two struggle with) and much modern
programming language research is done using operational semantics (_Types and Programming 
Languages_, for instance, or any number of Simon Peyton-Jones' papers on Haskell TODO). But as 
theoretical construct, an operational semantics looks a lot like an interpreter, which the book 
already provides; so there's less to be gained there. (Indeed, later in this paper we will build an 
interpreter in Isabelle for testing purposes; with the exception of its handling of nontermination, 
it looks just like defining the operational semantics in Isabelle would.) Providing an elementary 
tutorial in denotational demantics is not an unserved market (
https://archive.org/details/denotationalsema0000schm and 
https://archive.org/details/Hanne_Riis_Nielson_Flemming_Nielson__Semantics_with_Applications, for 
instance), but the author thought something shorter than a textbook but larger than a blogpost might 
be of interest, and wanted to try his hand at it. And Lox doesn't have concurrency, so that's not a 
roadblock.\<close>

text \<open>Then, there's simply happenstance: at a critical moment in writing this paper, when the author 
was about to bite the bullet and commit to defining an _operational_ semantics for Lox, he came 
across a paper by Jeremy G. Siek ("Revisiting Elementary Denotational Semantics", 
https://arxiv.org/pdf/1707.03762) which showed how to use denotational semantics in Isabelle 
specifically in a quite simple way. It was too interesting an idea to pass up trying out, and it 
worked well; so denotational semantics it is.\<close>

section \<open>Denotational Semantics\<close>

text \<open>What, then, is denotational semantics? The basic principle is straightforward and attractive: 
rather than defining the meaning of a program indirectly via a set of transition rules (as in 
operational semantics), or skipping meaning entirely by defining directly what properties can be 
proven about various language constructs (as in axiomatic semantics), denotational semantics assigns 
to each program a mathematical object _as_ its meaning. This permits proofs about programs to be
performed directly "in mathematics", where there is already a centuries-deep body of understanding 
and technique. Optimizing \<open>x := y + 5 + y + 4;\<close> to \<open>x := 2 * y + 9;\<close>, for instance, in operational 
semantics requires a proof about machine transitions or rewrite sequences; in axiomatic semantics it 
requires showing that every fact provable about the one is provable about the other. In denotational 
semantics there is almost nothing to be proved: the denotation of each term is simply identical. 
This ease of use is enhanced by a principle called "compositionality": that the meaning of a 
program be expressible _purely_ in terms of the meanings of its parts*. This principle may seem 
clearly desirable or even necessary; but it imposes some significant theoretical challenges in 
defining a denotation, as will become clear as we go along.\<close> 

text \<open>*Axiomatic semantics usually are also compositional; operational semantics rarely are. It's 
possible that not needing to conform to this restriction is part of the reason operational semantics 
are more popular nowadays - at the very least, it definitely does lower the bar to entry, as we 
shall see.\<close>

text \<open>The main challenge with denotational semantics is finding the right sort of mathematical 
objects to represent programs. Generally speaking, we build a value domain* out of base types 
(integers, booleans, strings, and so forth), combined with product, disjoint sum, and function
constructors. This makes it sound a lot like a functional language algebraic datatype, and indeed we
will use Isabelle's built in datatype functionality to model products and sums; but there's a 
problem for functions. Lox has first-class functions, which means that a value can be a function; 
this means trouble for the naive definition of the value domain:
\<open>datatype value = VNum int | VBool bool | VFun (value list \<Rightarrow> value) | ...\<close>. There's an obvious 
cardinality problem here: there are simply more \<open>value list \<Rightarrow> value\<close> functions than there are 
\<open>values\<close>, but we've asserted there's an injection from the former into the latter. From here it's 
possible to prove anything, since we have a contradictory definition. Isabelle simply won't let us 
define a datatype like this. You can define this datatype in ML or Haskell or even Java (for a 
Java-ish understanding of "datatype") because, as logics, most prgramming languages are 
inconsistent and don't care; and the cardinality problem doesn't arise because in eg ML, \<open>->\<close> isn't 
the type of _all_ functions but rather the type of all _computable_ functions, and there's a whole 
lot less of those.\<close>

text \<open>*The word domain here is standard, but a little awkward, since the denotation function takes 
_ASTs_ as its domain (in the function sense) and domains (in the semantics sense) as its range. We 
will avoid the function terminology as much as possible to reduce confusion, instead preferring the 
more computational "input" and "output".\<close>

text \<open>In the early 1970s, Dana Scott and Christopher Strachey developed a formal mathematical 
treatment of this [TODO reference]: they represented the untyped lambda calculus with a domain that 
included, not functions from values to values, but "Scott-continuous" functions only, where 
continuity means not the continuity you may be familiar with from calculus but was instead defined 
in terms of a a relation on values called a chain-complete partial order. This was the key technical 
development that made meaningful denotational semantics possible (1970s-style imperative languages 
don't need to represent first-class function values, but it turns out that you run into a related 
problem when defining a compositional semantics for imperative loops, and the same solution works 
there as well). The Scott-Strachey domain is a complicated object, however, and it takes a good deal 
of groundwork to define just what continuous functions over a chain-complete partial ordered set 
are, let alone prove that your particular implementation really is one.\<close>

text \<open>We'll use a simpler technique, the Elementary Denotational Semantics mentioned in the 
introduction. Rather than using a proper function, even a restricted one, we'll start by 
representing the function by finite slices of its graph; that is, by a finite set of \<open>value \<times> value\<close> 
input-output pairs. This resolves the cardinality problem, and Isabelle is happy to accept datatypes 
that have \<open>fset\<close>s in them, even ones with recursive types. The problem now is that the "actual" 
function isn't finite: even a Scott-continuous function can have an infinite number of possible 
well-defined inputs. We solve this by having our domain not be values directly, but rather _sets_ of
values: each individual function is only defined on a finite approximation to the "actual" function, 
but since any _particular_ program execution will only exercise a finite portion of the function 
graph, we can always find an approximation in the set that is "good enough" for its purposes.\<close>

text \<open>A simpler example of the same technique that may be helpful for intuition: we want to 
represent the infinite list  \<open>[0, 1, 2,...]\<close> in Isabelle, which does not permit infinite lists. So 
instead we take the infinite _set_ \<open>{ [0 ..< n] | n. True }\<close>: each member of the set is a finite 
list, but it is easy to approximate the n-length prefix of the infinite list to any given n, since 
you can always find a list in the set that includes n and all numbers below it. Our value domain 
will have a more complex but essentially similar property.\<close>

text \<open>Using this technique, we will be able to define a fully-featured and compositional 
denotational semantics for Lox. Even without ccpos, though, there's a lot of groundwork to cover, so
let's get started.\<close>

end