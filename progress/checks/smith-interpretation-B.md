# Independent mathematical reading of the Smith API batch

Throughout, inclusion of morphism properties is pointwise implication, and $P\sqcap Q$ means that a morphism belongs to both $P$ and $Q$. Parentheses in $P.rlp.llp$ are $(P.rlp).llp$: maps with the left lifting property against every map having the right lifting property against $P$. In items 4–7 it is useful to abbreviate
$$T=I.rlp.llp\sqcap W.$$
This is only an abbreviation, not an extra definition in the batch.

## 1. One-summand colimit pushout

For a discrete index type $\alpha:Type\,w$, the natural transformation $\tau$ has one component $\tau_k:X_k\to Y_k$ for every $k$. The hypotheses say:

* at the distinguished index $i$, $\tau_i$ belongs to $K$;
* at every $k\ne i$, $\tau_k$ is an isomorphism.

Thus only the distinguished component is allowed to be non-isomorphic, and even it is not required to be non-isomorphic: it need only satisfy $K$. The other components need not be identities on the nose. The two colimits are assumed to exist; no global coproduct existence hypothesis is needed here.

The map `colimMap τ` is the single induced map
$$\operatorname{colim}X\longrightarrow\operatorname{colim}Y.$$
It is defined using all the components of $\tau$, but only $\tau_i$ is a non-iso input. Informally, the other summands change only up to isomorphism, while the $i$-summand changes by $\tau_i$. The conclusion is $K(\operatorname{colimMap}\tau)$, not merely the already-assumed $K(\tau_i)$, and not a conjunction asserting $K(\tau_k)$ for all $k$. The cobase-change stability is what allows the global colimit map to be obtained from the one selected map via the relevant pushout.

## 2. Coproduct saturation

The conclusion means: for **every** index type $\alpha:Type\,w$ and every family $f_a:X_a\to Y_a$ with $K(f_a)$ for all $a$, the induced coproduct map
$$\coprod_a X_a\longrightarrow\coprod_a Y_a$$
belongs to $K$. There is no finiteness or well-order restriction on the coproduct index in the conclusion.

The categorical prerequisite is `HasCoproducts.{w} C`: all $w$-small coproducts in $C$ exist. This is existence of colimits in $C$, not closure of $K$ under anything.

There are only two separately displayed stability binders on $K$:

1. closure under cobase change, i.e. pushouts along arbitrary maps;
2. closure under transfinite composition for the $w$-small well-ordered shapes covered by `IsStableUnderTransfiniteComposition.{w}`.

Transfinite-composition stability also yields multiplicativity of $K$ (identities and ordinary composition). This derived identity/composition closure is the third closure ingredient if the wording calls for “three closure assumptions”; it is **not** a third independent premise in the signature. So a description listing three independent hypotheses would overstate the binder structure. Likewise, `HasCoproducts` must not be confused with a third stability condition on $K$. Nothing in the statement asserts stability for coproducts in universes larger than $w$.

## 3. Density and its API

For fixed morphism properties $J,I,W$, `IsDenseBetween J I W` says precisely
$$\forall i\in I,\ \forall f\in W,\ \forall sq:i\Rightarrow f,\quad
\exists P,Q,\ j:P\to Q,\ a:i\Rightarrow j,\ b:j\Rightarrow f$$
such that $j\in J$ and $b\circ a=sq$ as morphisms of the arrow category. Here $i\Rightarrow f$ denotes a commutative square, not a natural transformation or a map in $C$ from $i$ to $f$.

The order of quantifiers matters. $J$ is fixed before all squares. For each individual $(i,f,sq)$, the objects $P,Q$ may depend on $i$, $f$, **and $sq$**; consequently $j,a,b$ may also depend on all of them. No single $j$ need work for every square with the same $i$, and no choice function or computable witness is supplied. Equality `a ≫ b = sq` requires the two squares to compose to the original square, not just that their underlying object maps happen to exist.

The definition does not impose $I\le J$, so a general source map $i\in I$ need not itself belong to $J$. It need only admit a factorization of each square through some member of $J$.

`of` is just an introduction/constructor for exactly this universally quantified defining property; it adds no smallness, accessibility, or lifting conclusion. `exists_factorization` is just elimination for one chosen $i$, proof of $I i$, one $f$, proof of $W f$, and one square. It returns the existential witnesses $P,Q,j$, the proof $J j$, and $a,b$ with their composition equality. Neither lemma gives uniform witnesses.

In the discrete `Fin 2` example, every morphism is an identity at one of the two objects, and $J$ consists of both identity-arrow maps. Choosing $j=i$, $a=\mathrm{id}_{Arrow.mk\ i}$, and $b=sq$ factors the square through $i$. In this particular example $J i$ is therefore automatic whenever $i$ is a morphism in the category; this is not a general consequence of density. The example is useful but very degenerate, since there are no nonidentity arrows.

## 4. Lifting consequences

### 4.1 Density gives one orthogonal inclusion

From `h : IsDenseBetween J I W`, the first lemma concludes
$$W\sqcap J.rlp\ \le\ I.rlp.$$
In words, if $f$ is in $W$ and has the right lifting property against every $J$-map, then $f$ has the right lifting property against every $I$-map. Factor a lifting square $i\Rightarrow f$ through some $j\in J$, lift the $j$-square, and obtain the required lift for the original square.

This is only an inclusion of right-lifting classes. It is not an equality, does not say $I.rlp\le W$, and does not by itself identify $J.rlp.llp$ with $T$.

### 4.2 A small-object saturation inclusion

The second lemma assumes:

* the $w$-small object argument for $J$;
* stability of $K$ under retracts and under cobase change;
* $w$-small coproduct stability and $w$-small transfinite-composition stability of $K$;
* $J\le K$.

Its conclusion is exactly
$$J.rlp.llp\le K.$$
The mathematical mechanism is to factor a map using the small object argument, use $J\le K$ and the closure hypotheses to put the cellular part in $K$, and use lifting plus retract stability to put the original map in $K$. The statement does not prove equality with $K$. Here coproduct stability **is** an explicit instance binder.

### 4.3 The dense-generator equality

For the third lemma, again write $T=I.rlp.llp\sqcap W$. The inputs are:

* all $w$-small coproducts in $C$;
* the $w$-small object argument for $J$;
* two-out-of-three and retract stability for $W$;
* cobase-change and $w$-small transfinite-composition stability for $T$;
* $hJ:J\le T$, so every $J$-map is both in $I.rlp.llp$ and in $W$;
* `hd : IsDenseBetween J I W`, with $J$ as the intermediate class, $I$ as the source class, and $W$ as the target class.

The conclusion is the equality
$$J.rlp.llp=T,$$
not merely the left-to-right inclusion. The preceding saturation lemma supplies $J.rlp.llp\le T$ (with retract stability of $T$ obtained from that of $W$ and of $I.rlp.llp$), while the density and weak-equivalence arguments give the reverse inclusion.

There is no `I.IsSmall`, no $hI:I.rlp\le W$, no solution-set condition, and no local-presentability premise in this lemma. There is also no explicit `[T.IsStableUnderCoproducts.{w}]` binder. Instead, coproduct stability of $T$ is constructed internally by item 2 from `HasCoproducts`, cobase-change stability, and transfinite-composition stability. This contrasts with 4.2, where coproduct stability of the target class is an explicit hypothesis.

## 5. Construction of a small dense generator

Assume $C$ is locally $w$-presentable, $I$ is $w$-small, $W$ has two-out-of-three, and
$$hI:I.rlp\le W,\qquad hW:SolutionSetConditionAt.{w}\ W\ I.$$
The conclusion is
$$\exists J,\quad J.IsSmall.{w}\ \land\ J\le I.rlp.llp\sqcap W\
\land\ IsDenseBetween\ J\ I\ W.$$

Thus the new smallness conclusion is about the constructed $J$. Smallness of $I$ was an input; neither $W$ nor the class of all solution-set maps is asserted to be small as an output. Every map placed in $J$ lies in both $I.rlp.llp$ and $W$, but $J$ need not equal this entire intersection, need not be contained in $I$, and need not contain each source map $i$.

The solution-set condition supplies, for each source $i\in I$, a $w$-small $W_0\le W$ through which all squares from $i$ to arbitrary $W$-maps factor, with an intermediate factorization selected per square. The construction uses those solution-set squares, a pushout, and an ordinary small-object factorization. This provenance explains why the resulting maps satisfy the two memberships and density. It does not turn the witness $J$ into a named or computable construction: the theorem's displayed result is existential.

Density remains a per-square factorization assertion. It is not injectivity of a map between classes, density of a subcategory in another usual sense, or a uniform choice of one intermediate object for all squares. Local presentability of $C$ and smallness of $I$ are real hypotheses, but there is no separate accessibility hypothesis on, or accessibility conclusion about, $W$. A solution-set condition should not be renamed “accessibility of $W$.”

In particular, $W.IsStableUnderRetracts$ is absent from this helper's hypotheses. It is needed at later stages, but should not be retroactively inserted into this statement. This lemma also does not output a model category or the equality $J.rlp.llp=T$; treating it as the full Smith existence result would be overstrong.

## 6. The named model structure

For fixed parameters satisfying the stated context—local presentability, small $I$ and $J$, two-out-of-three and retract stability of $W$, pushout/transfinite-composition closure of $T$, $hI:I.rlp\le W$, $hJ:J\le T$, and density of $J$ between $I$ and $W$—the declaration
```lean
noncomputable def smithModelCategory : ModelCategory C
```
has a model category as its actual return type. It is not an `Exists` proposition. Its noncomputable implementation chooses a witness from a private existence theorem, but consumers receive that chosen `ModelCategory C` and can state equations about it. There is no assertion that this choice is unique, canonical, computable, or independent of the proofs/parameters.

For this named structure, the API gives the following exact equalities of morphism properties:
$$\begin{aligned}
weakEquivalences &= W,\\
cofibrations &= I.rlp.llp,\\
fibrations &= (I.rlp.llp\sqcap W).rlp=T.rlp,\\
trivialCofibrations &= I.rlp.llp\sqcap W=T,\\
trivialFibrations &= I.rlp.
\end{aligned}$$
Thus both the exact fibrations and exact trivial fibrations **are present**; it would be inaccurate to report only inclusions or only the weak-equivalence/cofibration formulas. The trivial-cofibration formula also agrees with the general description “cofibrations intersect weak equivalences.” The trivial-fibration formula agrees with $(I.rlp.llp).rlp=I.rlp$ and the model-category lifting identifications.

These formulas concern the particular chosen `smithModelCategory`, not every model category on $C$. The hypotheses remain prerequisites for applying the constructor; the definition is not an unconditional Smith theorem. In the stated context, $J$ and density are inputs, unlike item 7 where a small $J$ is produced from a solution-set condition.

`instance_reducible` only changes transparency during relevant instance elaboration. It adds no model-category axiom, class equality, computability, or extra mathematical strength, and it does not make the displayed class equalities automatically definitional equalities.

## 7. Exact central existence corollary

The hypotheses, in their displayed order and with their exact scopes, are:

1. local $w$-presentability of $C$;
2. the properties $W,I$;
3. $w$-smallness of $I$;
4. two-out-of-three and retract stability of $W$;
5. $hI:I.rlp\le W$ (not $I\le W$);
6. cobase-change and $w$-small transfinite-composition stability of $T=I.rlp.llp\sqcap W$;
7. the $w$-small solution-set condition for $W$ at $I$.

There is no $J$ input. The conclusion reads, with association made explicit,
$$\exists M:ModelCategory\ C,\quad
 weakEquivalences_M=W\ \land\ cofibrations_M=I.rlp.llp\
 \land\ \bigl(\exists J,\ J.IsSmall.{w}\ \land\
 J.rlp.llp=I.rlp.llp\sqcap W\bigr).$$

So $M$ is existential, not a named function of the inputs in this theorem. The inner $J$ is syntactically inside the scope of $M$ and may therefore depend on the selected $M$ as far as the statement alone is concerned. The proof nevertheless first obtains a small dense $J$ from item 5 and then uses it to instantiate item 6.

The only stated properties of the output $J$ are its $w$-smallness and
$$J.rlp.llp=T.$$
This is not $J=T$, not $J.rlp.llp=I.rlp.llp$, and not generation of all cofibrations by $J$: it identifies $J.rlp.llp$ with the trivial cofibrations $I.rlp.llp\sqcap W$. The proof's additional facts $J\le T$ and `IsDenseBetween J I W` are not conjuncts exported by this corollary.

The central statement also does not list fibrations or trivial fibrations as explicit conjuncts. However, exact fibrations follow separately: applying RLP to $J.rlp.llp=T$ and using $(J.rlp.llp).rlp=J.rlp$ gives
$$J.rlp=T.rlp,$$
which is the fibration class of the constructed model structure. Similarly the model-category lifting identities give trivial fibrations $(I.rlp.llp).rlp=I.rlp$. One should distinguish these derivable API consequences from the literal three-part existential conclusion shown above.

The proof uses item 5 for $J$, item 4 for the $J.rlp.llp=T$ equality, item 2 to derive coproduct stability, and item 6 for the named model category. Consequently there is no explicit coproduct-stability premise in item 7: it is built internally from the other closure hypotheses and coproducts available in the locally presentable category. There is also no explicit accessibility assumption on $W$. That does not mean there are no smallness hypotheses—local presentability of $C$, smallness of $I$, the solution-set condition, and the universe bounds are all essential parts of the statement.

Finally, item 7 and item 6 have different API roles: item 7 packages existential existence and a small-generator output, while item 6 provides an actual named, albeit noncomputably chosen, `ModelCategory C` under its own hypotheses.

## 8. Non-vacuity witnesses and their limits

The three examples do provide useful non-vacuity evidence:

* The discrete `Fin 2` example exhibits the new density definition and its factorization API in a concrete category. Its identity-only nature makes it easy, so it does not test interesting nonidentity lifting problems.
* The `Type` example with $K$ the isomorphisms gives a concrete instance of coproduct stability, showing that the relevant closure conclusion is usable in a standard category with a standard morphism property.
* The `Type` instantiation with $W=\top$ and $I$ generated by the singleton map $\emptyset\to *$ produces an actual model structure whose weak-equivalence class is exactly $\top$. Thus the central existence/named-construction pipeline has at least one concrete instantiation; “weak equivalences $=\top$” does not itself say that every other structure class is $\top$.

These examples discharge non-vacuity in the limited sense above. They do not prove that all hypotheses are necessary, that arbitrary $W$ is accessible, that density witnesses can be chosen uniformly, or that lifting classes have been computed in other examples. Nor does success in `Type` justify importing its concrete lifting-class descriptions into unrelated categories.

## Strength/API audit

The principal traps are therefore source/API distinctions rather than compilation questions:

* Item 2 has two independent stability binders plus coproduct existence; identity/composition closure is derived from transfinite-composition stability, not another premise.
* Density and its introduction/elimination lemmas provide per-square existential witnesses only, with no $I\le J$ condition and no uniform choice API.
* The three lemmas in item 4 have progressively stronger purposes; only the last is an equality. Its lack of small-$I$, $hI$, and explicit coproduct-stability binders must not be confused with their presence elsewhere in the batch.
* Item 5 is a conditional small-dense-generator helper, not a model-structure theorem and not an accessibility theorem for $W$.
* Item 6 is genuine named model-category data and includes exact fibration and trivial-fibration formulas; item 7 is existential as written, with those further formulas derived separately.
* The examples demonstrate usability, not hypothesis-minimality. No counterexamples establishing necessity of two-out-of-three, retract stability, $hI$, the solution-set condition, or the closure assumptions are included in the displayed batch. Accordingly, no claim that these hypotheses are minimal, or conversely redundant, is justified by these declarations alone.

Nothing in the shown signatures defines an unconditional Smith constructor, a uniform/skolemized density witness, or an accessibility proof for $W$. Such content should not be silently attributed to the batch. Conversely, the absence of those extras is not a mathematical counterexample to the theorems that are actually stated.
