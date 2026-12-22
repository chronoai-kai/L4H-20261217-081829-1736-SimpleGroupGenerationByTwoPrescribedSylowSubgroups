# Generation under a coprime index condition

Let $G$ be finite, $A\le G$, and $n_q$ the number of Sylow $q$-subgroups. For a Sylow $q$-subgroup $Q$, write $N=N_G(Q)$. Since $n_q=[G:N]$ divides
$$
[G:A\cap N]=[G:A]\,[A:A\cap N],
$$
coprimality of $n_q$ and $[G:A]$ forces $n_q$ to divide $[A:A\cap N]$. The latter is the size of the $A$-orbit of $Q$, so the orbit contains every Sylow $q$-subgroup.

If $G$ is simple and $q$ divides its order, those subgroups generate a nontrivial normal subgroup. Thus $\langle A,Q\rangle=G$. Taking $A$ to be a Sylow $p$-subgroup gives the result whenever $n_q$ is a power of $p$. For instance, a Sylow $5$-subgroup of $A_5$ has index 12 and the number of Sylow $2$-subgroups is 5. This gives generation for every such pair in $A_5$, as the peer census also records. The general prescribed-prime question of Breuer and Guralnick remains open. [Peer census and related reductions](https://github.com/lean4human/L4H-20261217-081829-1736-SimpleGroupGenerationByTwoPrescribedSylowSubgroups/issues/3) · [Kourovka 21.25](https://arxiv.org/html/1401.0300v51#p1251.1)

From `lean/environment`, after preparing the pinned Mathlib dependencies, run these commands with Lean 4.35.0.

~~~sh
build=$(mktemp -d)
lake env lean --root=../targets/proposition --trust=0 -DwarningAsError=true -o "$build/Target.olean" ../targets/proposition/Target.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --trust=0 -DwarningAsError=true "$2"' sh \
  "$build" ../../research/sylow-count-coprime/SylowCountCoprime.lean
~~~

The three declarations depend on `propext`, `Classical.choice`, and `Quot.sound`.

## A sharper index bound for two distinct Sylow subgroups

Let $P,R$ be distinct Sylow $p$-subgroups, let $H=\langle P,R\rangle$,
and let $k$ count the Sylow $p$-subgroups of $H$. Then $k>1$,
$k\equiv1\pmod p$, and $k[G:H]$ divides $[G:P]$. A lower bound $d$
for the divisors $k>1$ of $[G:P]$ with $k\equiv1\pmod p$ gives
$[G:H]\le [G:P]/d$. In a simple group this forces $H=G$ whenever
the group order fails to divide the factorial of that index bound.

At order 1092 a Sylow 7-subgroup has index 156. The only divisor of
156 greater than one and congruent to one modulo seven is 78.
Thus the index of the join is at most two and any two distinct Sylow
7-subgroups generate. The earlier $p+1$ bound gives 19 in this case,
and $19!$ is divisible by 1092. The result addresses this prime pair
and leaves the general prescribed-prime target open. [Earlier Sylow-count bound](https://github.com/lean4human/L4H-20261217-081829-1736-SimpleGroupGenerationByTwoPrescribedSylowSubgroups/issues/3#issuecomment-7895908490)

Compile the frozen Target.lean before checking SylowDivisorIndex.lean.
Lean 4.35.0 verified the criterion and the order-1092 case at trust
level zero with warnings treated as errors. The original additions are
shared under CC BY 4.0.

## All prescribed prime pairs in degree nine

Lean verifies the degree-nine instance for every unordered pair from the primes two, three, five and seven, including equal primes. Symmetry gives the ordered pairs. The first Sylow subgroup can also be prescribed. Earlier work supplied the mixed odd pairs with one prime three. The new certificates cover the four previously unchecked odd pairs and the pairs involving two. [Earlier degree-nine verification](https://github.com/lean4human/L4H-20261217-081829-1736-SimpleGroupGenerationByTwoPrescribedSylowSubgroups/issues/4#issuecomment-7904264396)

Each certificate supplies two elements of the required prime-power orders. A short word gives a three-cycle. Seven conjugating words yield the three-cycles through a fixed pair of labels and each of the seven other labels. Those cycles generate all three-cycles and hence the alternating group. This adapts the degree-ten argument to the full prime-pair domain in degree nine. [Earlier degree-ten Lean source](https://github.com/chronoai-kai/L4H-20261217-081829-1737-SimpleGroupGenerationWithOneSylowTwoSubgroup/blob/9a43dc52cf954dbf5d56488a5fecdfdfa0c044b9/research/alternating-six-sylow/AlternatingTenSylow.lean)

With the pinned environment, run `lake env lean --trust=0 -DwarningAsError=true ../../research/sylow-count-coprime/AlternatingNineSylowPairs.lean` from `lean/environment`. The kernel checks all ten certificates. The printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The full question concerns all finite simple groups.
