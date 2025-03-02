theory Memory
  imports Resolver
begin

section \<open>Memory\<close>

text \<open>We need one useful abstraction before we can define the Isabellox values. Lox is an imperative
language, with variables that can change their value over the course of execution, and object 
instances passed and assigned with by-reference semantics. Thus, when we finally build our semantic 
definition of Lox, we will need not just an environment mapping names to values, like a 
purely-functional language might have, but two parts: an environment mapping names to addresses, and 
a memory, with some fairly sophisticated behaviours attached. The environment can (and will) be 
represented just by a simple function; the memory needs an abstraction, which we now provide.\<close>

text \<open>Addresses are just \<open>nat\<close>s. A memory consists of a heap marker, showing the point above which 
new addresses can be allocated, and a map from addresses to data values or pointers. Similarly to 
the implementation-level use of pointers in Java or Python - or Lox - the user of the memory does 
not need to be aware of the existence of the latter. Our memory lookup operation will automatically 
follow the pointers down to the root value. But they _will_ be necessary for implementing the 
behaviour of Lox object instances, which have a persistent, by-reference identity.\<close>

datatype addr = Addr nat

datatype 'v memory = Mem nat "addr \<Rightarrow> 'v + addr"

definition empty_mem :: "'v memory" where
  "empty_mem \<equiv> Mem 0 (\<lambda>x. undefined)"

text \<open>We provide the three basic memory operations: allocate a new value into the memory, returning 
the allocated address and an updated memory; update the value associated with a particular address 
and again return the altered memory; and lookup the value at an address. The first two are quite 
simple.\<close>

primrec alloc :: "'v memory \<Rightarrow> 'v \<Rightarrow> addr \<times> 'v memory" where
  "alloc (Mem hp mem) v = (Addr hp, Mem (Suc hp) (mem(Addr hp := Inl v)))"

primrec update :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v \<Rightarrow> 'v memory" where
  "update (Mem hp mem) a v = Mem hp (mem(a := Inl v))"

text \<open>The existence of pointers makes \<open>lookup\<close> nontrivial. We must chase the pointers down to the 
root value; but this is a process not ever guaranteed to end. (Consider the memory 
\<open>Mem 2 [0 \<mapsto> Inr (Addr 1), 1 \<mapsto> Inr (Addr 0)]\<close>, for instance.) Rather, we must make sure that we 
have constructed our memories so that the process terminates automatically. Fortunately, since the 
Lox language provides no way for a program to manipulate the underlying pointers directly, we can 
arrange so that no pointer _ever_ points to another pointer, giving us a fairly trivial proof of 
termination.\<close>

primrec lookup :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v" where
  "lookup (Mem hp mem) a = (case mem a of
      Inl v \<Rightarrow> v
    | Inr a' \<Rightarrow> projl (mem a'))"

text \<open>This does impose a new obligation on us, though: we must now ensure that memory-validity is 
preserved by all operations. (We also take the opportunity to ensure that no pointer ever points 
out of allocated memory.)\<close>

primrec valid_memory :: "'v memory \<Rightarrow> bool" where
  "valid_memory (Mem hp mem) = (\<forall>a < hp. case mem (Addr a) of
      Inl v \<Rightarrow> True
    | Inr (Addr a') \<Rightarrow> a' < hp \<and> isl (mem (Addr a')))"

lemma empty_mem_valid [simp]: "valid_memory empty_mem"
  by (simp add: empty_mem_def)

lemma alloc_valid [simp]: "alloc mem v = (a, mem') \<Longrightarrow> valid_memory mem \<Longrightarrow> valid_memory mem'"
  by (induction mem) (auto simp add: less_Suc_eq split: sum.splits addr.splits)

lemma update_valid [simp]: "valid_memory mem \<Longrightarrow> valid_memory (update mem a v)"
  by (induction mem) (simp_all split: sum.splits addr.splits)

end