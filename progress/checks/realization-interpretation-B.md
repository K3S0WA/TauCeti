# Independent adversarial interpretation: WFS realization (GKR §3.1.2)

## Scope and conclusion

This is a semantic audit of `TauCeti/CategoryTheory/MorphismProperty/Realization.lean`, using its two direct Tau Ceti sources, the pinned Mathlib factorization/retract/lifting/WFS modules, and GKR pages 5–7 (especially footnote 3) and page 10 (Lemma 3.1). **No Lean build or compiler-success claim is made.** No external duplication search was made.

The source-faithful candidate is mathematically sound on the inspected points. In particular:

* the realized classes are the retract classes of the displayed first and second factors, not the arbitrary enclosing classes;
* the two cloven conditions fix the exact required underlying arrows and use only the one-law pointed/copointed structures;
* the realized-class equivalence has no hidden WFS premise in its backward direction;
* the arbitrary-enclosing-class equivalence correctly adds both class identities;
* the broad statement omitting those identities is false, with the requested inhabited identity-left/`top`/`top` counterexample.

## 1. Realized classes, enclosing classes, and GKR footnote 3

For a functorial factorization $f=i_f\gg p_f$, the candidate defines (lines 32–37) exactly
$$\mathcal L_F(f)\iff\exists g,\ \mathrm{Nonempty}(\mathrm{RetractArrow}\ f\ (F.i.app\ g)),$$
$$\mathcal R_F(f)\iff\exists g,\ \mathrm{Nonempty}(\mathrm{RetractArrow}\ f\ (F.p.app\ g)).$$
Thus these are the classes $\{i_g\}$- and $\{p_g\}$-retracts required by GKR p. 6, footnote 3. The original $L,R$ occur in the type `FunctorialFactorizationData L R` and supply only `F.hi : L i_g` and `F.hp : R p_g`; neither definition makes $L$ or $R$ the generated/retract closure of those factors.

`realizedData` (lines 74–80) reuses precisely `F.Z`, `F.i`, `F.p`, and `F.fac`, replacing only the two membership fields by the identity-retract witnesses `leftRetracts_i` and `rightRetracts_p`. Consequently `hasFactorization_realized` uses the original factorization, with no new factorization or accessibility assumption. Both realized classes are explicitly stable under retracts by transitivity of `RetractArrow`.

Footnote 3's uniqueness is indeed justified by the retract argument, and is not merely an assertion based on the definitions. If $(L,R)$ is a WFS and the displayed factors lie in $L,R$, then:

1. $\mathcal L_F\subseteq L$, since every $i_g\in L\ (=R.llp)$ and the left class of a WFS is retract-closed. Conversely, for $f\in L$, $f$ lifts against its own $p_f\in R$; `RetractArrow.ofLeftLiftingProperty F.fac_app` makes $f$ a retract of $i_f$.
2. Dually, $\mathcal R_F\subseteq R$ by retract closure, and $f\in R$ lifts against $i_f$, so `RetractArrow.ofRightLiftingProperty` makes $f$ a retract of $p_f$.

These are exactly `leftRetracts_eq_of_wfs` and `rightRetracts_eq_of_wfs` (lines 452–478). Hence any WFS compatible with the same $Z,i,p$ has the unique pair $(\mathcal L_F,\mathcal R_F)$. This is uniqueness of the **classes**, not uniqueness of chosen coalgebras, algebras, lifts, or fillers.

## 2. Exact cloven conditions

The raw sources define a copointed coalgebra by one law
$$A.str\gg F.copoint.app(A.obj)=1_{A.obj}$$
and a pointed algebra by one law
$$F.point.app(B.obj)\gg B.str=1_{B.obj}.$$
There is no multiplication, associativity, monad/comonad, or AWFS coherence field.

The candidate's conditions (lines 220–227) are literally
$$\forall f,\ \exists A,\quad A.obj=F.lFun.obj(f),$$
$$\forall f,\ \exists B,\quad B.obj=F.rFun.obj(f),$$
with $A,B$ ranging over those raw structures. The equalities fix the underlying arrows to be $i_f$ and $p_f$, respectively. This is not an unfixed `Nonempty (Coalgebra ...)` proposition, which could be witnessed at an unrelated object. Nor is an algebra/coalgebra morphism or any naturality of choices in $f$ demanded.

The component lemmas are specialized helpers under the candidate's nested `CopointedEndofunctor.Coalgebra` and `PointedEndofunctor.Algebra` namespaces, not generic laws for arbitrary (co)pointed endofunctors. Writing $s=A.str.right$ and $t=B.str.left$, they give
$$A.str.left=1,\qquad s\gg p_{A.obj}=1,\qquad A.obj.hom\gg s=i_{A.obj},$$
$$B.str.right=1,\qquad i_{B.obj}\gg t=1,\qquad t\gg B.obj.hom=p_{B.obj}.$$
The first two in each group come from the single counit/unit law; the last uses the structure square. These are exactly the cloven-map equations in GKR (2.9)–(2.10).

## 3. Canonical lift and both retract transports

Let $a=A.obj$, $b=B.obj$, and let $\varphi:a\to b$ be an arrow morphism. The endpoints are
$$A.str.right:a.right\to F.Z.obj(a),\qquad F.Z.map(\varphi):F.Z.obj(a)\to F.Z.obj(b),$$
$$B.str.left:F.Z.obj(b)\to b.left.$$
Therefore the candidate's `structuredLiftMap`
$$d=A.str.right\gg F.Z.map(\varphi)\gg B.str.left$$
has exactly type $a.right\to b.left$, as required for a diagonal.

Its left triangle is the ordinary calculation
$$a.hom\gg d=i_a\gg F.Z.map(\varphi)\gg t
 =\varphi.left\gg i_b\gg t=\varphi.left,$$
using respectively the coalgebra structure square/left identity, naturality of $F.i$, and the algebra left unit. Its right triangle is
$$d\gg b.hom=s\gg F.Z.map(\varphi)\gg p_b
 =s\gg p_a\gg\varphi.right=\varphi.right,$$
using the algebra structure square/right identity, naturality of $F.p$, and the coalgebra right counit. This verifies both candidate calculations (lines 149–180), including their orientations. `Arrow.hasLiftingProperty_iff` then packages exactly these lifts for every square.

For $f,g$, `hasLiftingProperty_i_p` transports the result along the fixed-object equalities $A.obj=F.lFun.obj(f)$ and $B.obj=F.rFun.obj(g)$. If $i$ is a retract of $i_f$ and $p$ is a retract of $p_g$, Mathlib's two verified transports apply in the correct order:

* `hg.rightLiftingProperty (F.i.app f)` moves the right map from $p_g$ to its retract $p$;
* `hf.leftLiftingProperty p` then moves the left map from $i_f$ to its retract $i$.

Thus `hasLiftingProperty_of_leftRetracts_rightRetracts` uses no WFS instance. Finally `isWeakFactorizationSystem_realized` supplies explicit factorization and the two explicit retract-stability instances to `IsWeakFactorizationSystem.mk'`; Mathlib's `mk'` derives the two exact orthogonality class equations from the lifting property and the retract argument. There is no circular WFS premise.

## 4. WFS-forward construction: sections, retractions, and only one law

Assume a WFS $(L,R)$ and $i_f,p_f\in L,R$. Write $Ef=F.Z.obj(f)$.

For the first factor, factoring $i_f$ gives $i_{i_f}:A\to E(i_f)$ and $p_{i_f}:E(i_f)\to Ef$ with $i_{i_f}\gg p_{i_f}=i_f$. The candidate's `firstFactorSelfSquare` is the square with top/right comparison maps $i_f$ and $1_{Ef}$; its commutativity is precisely that factorization equation. Since $i_f\in L$ and $p_{i_f}\in R$, choose a diagonal $\delta_f:Ef\to E(i_f)$. `i_firstFactorSection` and `firstFactorSection_p` are the two correct equations
$$i_f\gg\delta_f=i_{i_f},\qquad \delta_f\gg p_{i_f}=1_{Ef}.$$
Then
$$\widetilde\delta_f=(1_A,\delta_f):i_f\to L(i_f)$$
is an arrow morphism by the first equation, and composition with the copoint $(1_A,p_{i_f})$ is $(1_A,1_{Ef})$ by the second. This is exactly `firstFactorCoalgebra`; its object is definitionally $F.lFun.obj(f)$.

For the second factor, factoring $p_f$ gives $i_{p_f}:Ef\to E(p_f)$ and $p_{p_f}:E(p_f)\to B$ with $i_{p_f}\gg p_{p_f}=p_f$. The second self-square commutes by this equation. Since $i_{p_f}\in L$ and $p_f\in R$, choose $\mu_f:E(p_f)\to Ef$ satisfying
$$i_{p_f}\gg\mu_f=1_{Ef},\qquad \mu_f\gg p_f=p_{p_f}.$$
These are exactly `i_secondFactorRetraction` and `secondFactorRetraction_p`. Then
$$\widetilde\mu_f=(\mu_f,1_B):R(p_f)=p_{p_f}\to p_f$$
is an arrow morphism by the second equation, and composing the point $(i_{p_f},1_B)$ with it gives $(1_{Ef},1_B)$ by the first. This is exactly `secondFactorAlgebra` on $F.rFun.obj(f)$.

The WFS instance is used only in these forward existence constructions and in class identification. It is not an extra premise of the backward realized-class theorem. The choices are nonuniform and noncomputable where needed; no AWFS coherence is added.

## 5. The two valid equivalences and the role of the identities

The candidate's GKR Lemma 3.1 statement (lines 498–507) is the correct source-faithful equivalence
$$\mathrm{IsWFS}(\mathcal L_F,\mathcal R_F)
 \iff \mathrm{HasFirstFactorCoalgebra}(F)\land
      \mathrm{HasSecondFactorAlgebra}(F).$$
Forward, it applies the constructions above to `realizedData F`, which has the same $Z,i,p$. Backward, it invokes the lifting/factorization argument in §3. There is no hidden WFS premise backward.

For arbitrary enclosing $L,R$, the candidate instead states
$$\mathrm{IsWFS}(L,R)\iff
 \mathcal L_F=L\land\mathcal R_F=R\land
 \mathrm{HasFirstFactorCoalgebra}(F)\land
 \mathrm{HasSecondFactorAlgebra}(F).$$
Forward, both equalities are necessary consequences of a WFS, not optional extra data: §1 proves them using the retract argument, and §4 proves both cloven conditions. Backward, the cloven conditions give a WFS on $(\mathcal L_F,\mathcal R_F)$; rewriting by the two equalities gives exactly $(L,R)$. Thus the identities **together with the cloven conditions are sufficient**, and each identity is forced by the forward WFS hypothesis.

The reverse direction genuinely needs the class-identification data in this formulation. The identity-left example below shows that omitting the left identity is unsound even when the right identity and both cloven conditions hold. Dually, identity-right factorization in Type, $Z(f)=Y$, $i_f=f$, $p_f=1_Y$, has $\mathcal L_F=all$ and $\mathcal R_F=isomorphisms$, with identity cloven structures; enclosing $L=R=top$ leaves the right identity false while `top/top` still fails the self-lift below. No claim of independence or separate minimality of the two cloven conditions is made; that independence question is **declined**. Likewise no minimality claim about some additional “forward WFS” condition is inferred merely from which lemmas the proof uses.

There are no accessibility, smallness, local-presentability, or functor-accessibility premises. None is needed by these ordinary retract/lift arguments. GKR's surrounding accessible setting is not an extra hypothesis of Lemma 3.1's elementary realization equivalence. Local lifting data used to package retracts are not hidden WFS assumptions: where they come from a WFS, that premise is explicit and forward-only; where they come from cloven structures, §3 constructs them directly.

## 6. The false broad statement: identity-left with `top/top`

Work in Type. Define identity-left factorization by
$$Z(f)=X,\qquad i_f=1_X,\qquad p_f=f:X\to Y$$
for $f:X\to Y$. Functoriality is by the left components of arrow morphisms, naturality is immediate, and $1_X\gg f=f$. Since `top` contains every map, this gives a genuine `FunctorialFactorizationData top top`; the failure below is not an empty or inadmissible input.

Both cloven conditions hold. Here $L(f)=1_X$ and $R(f)=f$. On every specified $L(f)$, use the identity arrow-square as coalgebra structure; its counit is the identity square. On every specified $R(f)$, use the identity arrow-square as algebra structure; its unit is the identity square. These structures are on the exact fixed objects, so this is not a vacuous-witness argument.

Nevertheless `top/top` is not a WFS. Let $e:\varnothing\to Bool$ be the unique function and consider its self-square with components $1_\varnothing$ and $1_{Bool}$. It commutes, and $e$ belongs to both `top` classes, but a diagonal would have underlying function $Bool\to\varnothing$. No such function exists. Explicitly, $1_{Bool}$ cannot factor through $\varnothing$, so there is no self-lift.

The same factorization also explains the correction precisely. Retracts of identity arrows are isomorphisms, so $\mathcal L_F=isomorphisms$, not `top` (in particular $e$ is not an isomorphism). Every map is its own second factor, so $\mathcal R_F=top$. Thus the arbitrary-class theorem correctly rejects this enclosing pair through the left class identity while both cloven conditions remain true. This directly refutes
$$\mathrm{IsWFS}(L,R)\iff
 \mathrm{HasFirstFactorCoalgebra}(F)\land\mathrm{HasSecondFactorAlgebra}(F)$$
for arbitrary enclosing $L,R$. It is not valid to recast this counterexample as a vacuity proof.

## 7. Non-vacuity of the source-faithful theorem

Use the same $Z,i,p$, but take the realized enclosing classes $L=isomorphisms$ and $R=all$. This is the genuine `(isomorphisms, all maps)` WFS: every $f$ factors as $1_X\gg f$, isomorphisms lift against all maps, and any map with the left lifting property against every map is an isomorphism (a self-lift gives its two inverse equations). The identity cloven structures above also confirm the backward side of the theorem without circularly invoking that WFS.

For the concrete unique map $u:Bool\to PUnit$, the displayed factorization is visibly
$$Bool\xrightarrow{1_{Bool}}Bool\xrightarrow{u}PUnit.$$
The middle object is `Bool`, the first factor is exactly `id_Bool`, and the second is the original map. This is a concrete ordinary witness for both the realized classes and the fixed-object structures. No surjective/injective range factorization and no pinned range-WFS instance are needed or assumed.

The inspected candidate has public named constructions and computation lemmas for these structures, but no identity-left concrete example declaration of its own; the witness above is the precise non-vacuity check supplied by this interpretation, not a claim of an additional compiled test.

## 8. API, documentation, placement, and follow-up audit

* `leftRetracts`/`rightRetracts` have definitional membership lemmas, retract introduction, identity-factor witnesses, and stability instances. `realizedData` is consumed by factorization and by the backward direction of the final equivalence.
* `HasFirstFactorCoalgebra` and `HasSecondFactorAlgebra` have public introduction and elimination lemmas preserving the exact object equalities. Their principal downstream use, `hasLiftingProperty_i_p`, is present.
* `structuredLiftMap`, `structuredLift`, its computation rule, and both triangle lemmas form the expected public lift API. The WFS-forward section exposes the chosen lift structures, section/retraction, their component equations, the named coalgebra/algebra constructors, and object/component computation lemmas. These are actual named target declarations, not anonymous downstream tests.
* The docstrings accurately restrict the conditions to specified first/second factors and the class identities to WFS-compatible enclosing classes. The final docstring's “unique realized classes” is supported by the two retract-argument equalities above, not by uniqueness of structures.
* All declarations stay on the single realization topic in `FunctorialFactorizationData` or its specialized helper namespaces. Existing Mathlib retract transports and `IsWeakFactorizationSystem.mk'` are reused rather than duplicated. No unrelated mathematical target or global AWFS/monad/comonad coherence is introduced in the inspected module.
* `structuredLift` applies to arbitrary coalgebra and algebra objects, not merely the chosen structures on $i_f,p_f$, so it is suitable for the cloven-map follow-up. Extending this to categories of cloven maps requires no stronger AWFS laws and is outside this target.

**Recommendation:** retain the source-faithful realized-class theorem and the corrected arbitrary-enclosing-class theorem. Reject the broad biconditional without class identities. Compilation, scoped verification, live-PR duplication, and integration remain outside this independent semantic audit.
