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
