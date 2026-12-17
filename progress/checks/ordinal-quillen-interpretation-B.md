# Independent interpretation and review (ordinal-quillen-B)

## Verdict

The mathematical readings in the prompt are correct, with two qualifications. First, the ordinal declaration is a single packaged theorem: its first clause is logically independent of `kap` and `hlk`, but a caller of this exact theorem still has to provide the common arguments. Second, the discrete-terminal witnesses proposed for non-vacuity are consistency checks only; they are not present as examples in the inspected `Quillen.lean` and cannot test nontrivial orientations, necessity of hypotheses, or computations of model classes.

I inspected the current text of `TauCeti/CategoryTheory/Presentable/OrdinalChains.lean`, `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`, and the referenced definitions in this checkout's `.lake/packages/mathlib`. I made no source edits and ran no Lean build or elaboration. Accordingly, this is a source/API audit, not a fresh compilation verification, and no stale build output is being cited as verification.

## 1. Regular-cardinal chains

Let $\lambda$ and $\kappa$ be regular cardinals in universe $w$, with $\lambda\leq\kappa$. The conjunction `hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape lam kap hlk` says the following.

**(A)** If $C$ is a $\lambda$-accessible category, then every diagram indexed by the ordinal chain $\lambda.ord.ToType$ has a colimit in $C$. This is existence of colimits of that particular shape, not cocompleteness and not a preservation assertion.

**(B1)** If $F:C\to D$ is $\lambda$-accessible, then $F$ preserves colimits of shape $J$ for every essentially $w$-small $\kappa$-filtered category $J$. Here $J$ may have independent object and morphism universes $u_3,v_3$; `EssentiallySmall.{w} J` is exactly what permits transport to the small shapes used by `F.IsCardinalAccessible lam`. No accessibility or colimit-existence assumption on $C$ or $D$ is hidden in this clause.

**(B2)** The same $F$ preserves colimits of shape $\lambda.ord.ToType$. Preservation does not assert that the relevant colimits exist in either category.

The directions are right. For small shapes, $\lambda\leq\kappa$ makes every $\kappa$-filtered category $\lambda$-filtered, so a $\lambda$-accessible functor upgrades to a $\kappa$-accessible one (`Functor.isCardinalAccessible_of_le F hlk`). Independently, regularity of $\lambda$ supplies the existing instance that $\lambda.ord.ToType$ is $\lambda$-filtered. The chain clause does not need the upgrade to $\kappa$.

A useful counterexample to an overreading is $\lambda=\aleph_0$, $\kappa=\aleph_1$: the chain $\omega$ is $\aleph_0$-filtered, but not $\aleph_1$-filtered, since its countable set of objects has no upper bound in $\omega$. Thus one must not replace B2 by an assertion inferred from B1 at $\kappa$, nor claim generally that the $\lambda$-chain is $\kappa$-filtered.

Clause independence is mathematical, not quite an independent API: A uses neither $\kappa$ nor `hlk`, and B2 uses neither in its own proof, whereas B1 uses both $\kappa$ and the upgrade. Nevertheless, the sole public conjunction requires `lam`, `kap`, both `Fact ...IsRegular` instances, and `hlk` even if the caller only projects A. There are no additional source/target accessibility assumptions. The universes $w,v_1,v_2,v_3,u_1,u_2,u_3$ are otherwise independent.

The supplied example is valid in ordinary terms: `Type w` is $\lambda$-accessible and its identity functor is $\lambda$-accessible for every regular $\lambda$, so it instantiates A, B1, and B2. It is a genuine inhabitant of the hypotheses, but proves nothing about arbitrary categories or functors and gives no converse (chain-colimit existence or these preservation conclusions do not imply accessibility, nor recover `hlk`).

## 2. Quillen adjunctions: identity, composition, opposites

For $F:C\leftrightarrows D:G$ with $F\dashv G$, `adj.IsQuillen` means by definition

$$i\text{ a cofibration}\Longrightarrow F(i)\text{ a cofibration},\qquad
i\text{ a trivial cofibration}\Longrightarrow F(i)\text{ a trivial cofibration}. $$

Equivalently, for this same adjunction,

$$p\text{ a fibration}\Longrightarrow G(p)\text{ a fibration},\qquad
p\text{ a trivial fibration}\Longrightarrow G(p)\text{ a trivial fibration}. $$

The equivalence uses the two weak factorization systems and the adjunction's correspondence of lifting problems. In informal lifting notation, `llp_rlp` applied to a class $T$ means `T.rlp.llp`, namely $\operatorname{LLP}(\operatorname{RLP}(T))$, not `T.llp.rlp`. The actual crossover is correct: preservation of cofibrations by $F$ corresponds to preservation of trivial fibrations by $G$, while preservation of trivial cofibrations by $F$ corresponds to preservation of fibrations by $G$.

* `Adjunction.isQuillen_id C` gives the identity Quillen adjunction $1_C\dashv1_C$.
* If $F\dashv G$ and $H\dashv I$ are Quillen, `h₁.comp h₂` gives
  $$H\circ F\dashv G\circ I,$$
  written in Lean as `F ⋙ H ⊣ I ⋙ G`. A source cofibration is sent first by $F$ and then by $H$, and similarly for trivial cofibrations. Reversing either order would be wrong.
* If $F\dashv G$ is Quillen, `h.op` gives
  $$G^{op}:D^{op}\to C^{op}\quad\dashv\quad F^{op}:C^{op}\to D^{op}.$$
  Thus $G^{op}$ is the new left adjoint. In opposite model structures, cofibrations are opposites of fibrations and trivial cofibrations are opposites of trivial fibrations, so exactly the original right-Quillen property of $G$ proves the new left-Quillen property. This is not obtained by incorrectly using the two preservation properties of $F$.

`IsQuillen.comp` and `IsQuillen.op` are lemmas taking explicit proofs, not global instances; the slice lemmas instead take `[adj.IsQuillen]`, so an ordinary term `h : adj.IsQuillen` must be installed as a local instance when using them.

A Quillen adjunction is not thereby a Quillen equivalence: there is no assertion here about derived units/counits being weak equivalences or about an equivalence of homotopy categories. An explicit counterexample is Set with weak equivalences equal to isomorphisms and with cofibrations and fibrations equal to all maps. This is a model structure: the two lifting axioms hold because the relevant map is an isomorphism, and factorizations use an identity on one side. The cartesian adjunction
$$(-)\times\mathbf 2\dashv(-)^{\mathbf 2}$$
is Quillen, since every functor preserves isomorphisms and the two large classes are all maps. But all objects are bifibrant and localization at isomorphisms leaves Set, so its derived adjunction is not an equivalence: a singleton is not in the essential image of $(-)\times\mathbf 2$.

## 3. The two slice adjunctions

Assume $F\dashv G$ is Quillen.

**Over (`Adjunction.isQuillen_overPostAdjunctionRight adj Y`).** For $Y\in D$, this is an adjunction between $C/GY$ and $D/Y$. Its right adjoint is `Over.post G`. Its left adjoint sends $f:A\to GY$ to
$$FA\xrightarrow{F(f)}FGY\xrightarrow{\varepsilon_Y}Y.$$
The right-Quillen criterion applies because fibration and trivial-fibration membership in an over-category is detected by the underlying morphism `f.left`, and `Over.post G` leaves that underlying morphism as $G(f.left)$. No cofibrancy or fibrancy of $Y$ is assumed.

**Under (`Adjunction.isQuillen_underPostAdjunctionLeft adj X`).** For $X\in C$, this is an adjunction between $X/C$ and $FX/D$. Its left adjoint is `Under.post F`. Its right adjoint is `Under.post G ⋙ Under.map (adj.unit.app X)`, sending $g:FX\to B$ to
$$X\xrightarrow{\eta_X}GFX\xrightarrow{G(g)}GB.$$
The left-Quillen criterion applies because cofibration and trivial-cofibration membership in an under-category is detected by the underlying morphism `f.right`. Again there is no condition on $X$.

The four conditional helpers `IsLeftQuillen.overPost`, `IsLeftQuillen.underPost`, `IsRightQuillen.overPost`, and `IsRightQuillen.underPost` merely transfer the stated preservation property through the respective forgetful definitions. The final over proof uses right/over; the final under proof uses left/under. They are not unconditional claims that every postcomposition functor is Quillen, and they are not substitutes for the two named final adjunction declarations.

Do not confuse these with the alternates in `Comma.Over.Pullback`: `Over.postAdjunctionLeft` uses `Over.pullback (adj.unit.app X)` and assumes `[HasPullbacks C]`; `Under.postAdjunctionRight` uses `Under.pushout (adj.counit.app Y)` and assumes `[HasPushouts D]`. Neither alternate is the declaration above. In particular, no pullback enters the used over statement and no pushout enters the used under statement.

All the requested final/helper names occur publicly in the inspected current source. The actual final declaration names are the two names above, rather than merely the anonymous-looking statements `(Over...).IsQuillen` and `(Under...).IsQuillen`.

## 4. Arbitrary under-category base change

For every $x:X\to X'$, `Under.map x : Under X' ⥤ Under X` precomposes a structural map $X'\to A$ with $x$. Since a morphism in either under-category has the same underlying right morphism before and after this operation, `Under.isRightQuillen_map x` correctly says that `Under.map x` preserves fibrations and trivial fibrations. No condition on $x$ is needed.

A model category supplies finite colimits, hence the pushouts needed by `Under.mapPushoutAdj x`. That adjunction is
$$\operatorname{Under.pushout}(x)\dashv\operatorname{Under.map}(x),$$
and `Under.isQuillen_mapPushoutAdj x` obtains its Quillen property from the right-Quillen criterion. The proof does not separately invoke or assert a general lemma about arbitrary pushout functors preserving cofibrations. The conclusion does imply that this particular left adjoint preserves cofibrations and trivial cofibrations; it does not say that `Under.map x` does so, that $x$ is a cofibration, or that pushout along $x$ preserves arbitrary weak equivalences. No Quillen-equivalence assertion or necessity condition on $x$ is hidden here.

## 5. Non-vacuity, limits of the examples, and Q3

On the one-object discrete category `Discrete PUnit`, take weak equivalences, cofibrations, and fibrations all to be isomorphisms (the only morphism is an identity). Finite limits/colimits, factorization, lifting, two-out-of-three, and retract axioms are trivial. At the unique object and identity maps, the over/under categories and all the relevant functors are terminal/trivial. This gives consistent instantiations of the two slice statements and of under-base change at an identity.

A separate terminal-discrete instantiation likewise makes the identity, a composite of identity Quillen adjunctions, and the opposite identity adjunction well-defined and Quillen. These examples establish consistency/non-vacuity of the hypotheses, not necessity of any hypothesis, not converses, not general computations of the three classes, and not a nontrivial test of composition, opposites, or slice orientation. Only the `Type w`/identity example is actually present in the two inspected final files; the discrete-terminal witnesses just described are reviewer-supplied mathematical checks, not claims that such examples were compiled in `Quillen.lean`.

**Q3:** if the requested extra task is to prove hypothesis necessity/minimality or a stronger converse from these declarations, I explicitly decline it. Nothing in the declarations or terminal witnesses establishes such a result, and I assert none. The explicit $\omega$ counterexample in §1 and the Set adjunction in §2 only rule out the two specific overreadings identified there.
