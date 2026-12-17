# Can Sylow subgroups for any two prescribed primes generate a finite simple group?

## Original statement

Let $G$ be a finite simple group. For any primes $p,q$ dividing $|G|$, possibly equal, do there exist a Sylow $p$-subgroup $P$ and a Sylow $q$-subgroup $Q$ with $\langle P,Q\rangle=G$?

## Source or original work

T. Breuer and R. M. Guralnick proposed the question. T. C. Burness communicated it in the Kourovka Notebook. The Formal Conjectures authors give a Lean statement. Burness and Guralnick proved the nonabelian case when one of the primes is two.

## Definitions and assumptions

The simple group is nontrivial. The primes may coincide. The two subgroups are chosen after the primes and need not be distinct. Generation means the smallest subgroup containing both is the whole group.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Formal Conjectures, Kourovka Problem 21.25

https://raw.githubusercontent.com/google-deepmind/formal-conjectures/a7330d26342d285f7250d2f346ba1ecd394d9053/FormalConjectures/Kourovka/21_25.lean

File SHA-256: 6340b2991a1c4582a62eba91bd1d9b619d5e08c4c13ea01a929caf0e7a30e8c7

Formal Conjectures, Kourovka 21.25, question at lines 36 to 38 and declaration at lines 47 to 51

(T. Breuer, R. M. Guralnick). Let $G$ be a finite simple group and let $p_{1},p_{2}$ be any (not
necessarily distinct) prime divisors of $|G|$. Then can we always find Sylow $p_{i}$-subgroups
$H_{i}$ such that $G=\langle H_{1},H_{2}\rangle$?
