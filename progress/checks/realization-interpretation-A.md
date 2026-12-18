# Independent literal interpretation: WFS realization (GKR §3.1.2)

## Scope and conclusion

I inspected only the candidate `Realization.lean`, its two direct TauCeti sources, the pinned Mathlib factorization/retract/lifting/WFS sources, and GKR `gkr-1802.09889.pdf`, pages 5–7 (including footnote 3) and page 10 (Lemma 3.1). I did not inspect other candidates, progress reports, logs, or the other member's findings.

**Semantic verdict:** the candidate states the source-faithful realized-class theorem and the necessary correction for arbitrary enclosing classes. The realized classes are retracts of the factors, not the enclosing classes themselves. The cloven predicates fix the exact objects `Lf` and `Rf` and use the raw one-law structures. No accessibility, smallness, monad/comonad, or AWFS-coherence premise has been inserted. The broad equivalence without the class identities is false, not vacuously true. I found no mathematical statement mismatch in the candidate's final two equivalences.

This is an independent mathematical/source-fidelity audit only. I made no source edits and ran no Lean build or other compilation check. No compilation success is claimed.

## 1. Source baseline and hypothesis-by-hypothesis comparison

For `F : FunctorialFactorizationData L R`, the pinned factorization source supplies exactly:

- `Z : Arrow C ⥤ C`, `i : Arrow.leftFunc ⟶ Z`, `p : Z ⟶ Arrow.rightFunc`;
- `fac : i ≫ p = Arrow.leftToRight`, hence `i_f ≫ p_f = f`;
- only the enclosing-class memberships `F.hi f : L (F.i.app f)` and `F.hp f : R (F.p.app f)`.

It does **not** say that every member of `L` or `R` is a factor or a retract of a factor. The direct `Factorization.lean` source defines
`lFun F f = Arrow.mk (F.i.app f)`, `rFun F f = Arrow.mk (F.p.app f)`, with copoint and point components

- `copoint_f = (1, p_f) : Lf ⟶ f`;
- `point_f = (i_f, 1) : f ⟶ Rf`.

The direct `Pointed.lean` source defines a raw coalgebra by `obj`, `str : obj ⟶ L.obj obj`, and the single law `str ≫ ε.app obj = 𝟙 obj`; a raw algebra dually has `obj`, `str : R.obj obj ⟶ obj`, and only `η.app obj ≫ str = 𝟙 obj`. There is no multiplication or compatibility with multiplication.

Mathlib's `IsWeakFactorizationSystem L R` consists of `L.rlp = R`, `R.llp = L`, and `HasFactorization L R`. Its `mk'` needs factorization, stability of both classes under retracts, and all left/right lifts. These are exactly the ingredients used by the candidate.

GKR Definition 2.1 on page 5 gives the same WFS axioms. Footnote 3 on page 6 says that a functorial factorization factorizes at most one WFS, namely the one whose left and right classes are respectively the retracts of the `Lf` and the `Rf`. Page 7 identifies cloven maps with coalgebras/algebras for the above copointed/pointed endofunctors. Lemma 3.1 on page 10 says that a functorial factorization realizes a WFS iff each `Lf` admits coalgebra structure and each `Rf` admits algebra structure. The accessibility surrounding other results in the paper is not a hypothesis of this categorical equivalence.

## 2. Exact class, predicate, and equivalence signatures

### Realized classes and data

The candidate literally defines

- `leftRetracts F f := ∃ g : Arrow C, Nonempty (RetractArrow f (F.i.app g))`;
- `rightRetracts F f := ∃ g : Arrow C, Nonempty (RetractArrow f (F.p.app g))`.

The variable `g` ranges over **all** arrows; it is not restricted by `L`, `R`, or generation from those enclosing classes. The `Nonempty` packages the retract proof as data without changing the predicate's mathematical content. These are precisely GKR footnote 3's two classes.

`realizedData F` reuses the same `Z`, `i`, `p`, and `fac`. Its `hi` and `hp` are `leftRetracts_i` and `rightRetracts_p`, witnessed by identity retracts. It therefore does not silently reuse the old `F.hi` and `F.hp`, and it does not identify `leftRetracts F` with `L` or `rightRetracts F` with `R`. `hasFactorization_realized` is obtained from this same data.

Both realized classes have public `IsStableUnderRetracts` instances, proved by composing retracts with `Retract.trans`. This is the stability required by WFS `mk'`, not an assumption about the enclosing classes.

### Fixed-object, one-law cloven predicates

The definitions are literally

- `HasFirstFactorCoalgebra F := ∀ f, ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint, A.obj = F.lFun.obj f`;
- `HasSecondFactorAlgebra F := ∀ f, ∃ A : PointedEndofunctor.Algebra F.rFun F.point, A.obj = F.rFun.obj f`.

Thus the quantifier scope is `∀ f, ∃ structure-on-the-exact-specified-object`, not an unfixed `Nonempty` type and not merely the existence of some coalgebra/algebra somewhere. The equality of objects is part of each predicate. The structures carry exactly the raw `counit` and `unit` laws respectively. They are not monad algebras, comonad coalgebras, or AWFS (co)multiplications.

The second predicate's local structure variable is named `A` rather than `B`; this is only a binder name and causes no semantic difference.

### The two final equivalences

For the unique realized classes the candidate states

```text
IsWeakFactorizationSystem (leftRetracts F) (rightRetracts F) ↔
  HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F.
```

There is no hidden WFS assumption on the right or in the backward proof. In the forward proof, the WFS instance is for `(leftRetracts F, rightRetracts F)` and is applied to `realizedData F`; since that data has the same `Z`, `i`, and `p`, this yields structures for the original `F.lFun` and `F.rFun`, on their exact objects.

For arbitrary enclosing classes the candidate separately states

```text
IsWeakFactorizationSystem L R ↔
  leftRetracts F = L ∧ rightRetracts F = R ∧
    HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F.
```

The two equalities are explicit conjuncts. Backward, they are used only after constructing the WFS on the realized classes from the two cloven hypotheses. Forward, a WFS on `L,R` supplies both the class-identification lemmas and the cloven constructions. There is no circular instance and no extra WFS premise backward.

## 3. Construction and proof audit

### WFS implies the fixed-object structures

For the first factor, `firstFactorSelfSquare F f` is the square

```text
       i_{Lf}
 A ----------> E(Lf)
 |               |
i_f             p_{Lf}
 |               |
 v               v
 Ef ----id-----> Ef.
```

Its commutativity is `i_{Lf} ≫ p_{Lf} = i_f`. A lift `l : Ef ⟶ E(Lf)` satisfies exactly

- `i_f ≫ l = i_{Lf}`;
- `l ≫ p_{Lf} = 𝟙_{Ef}`.

`firstFactorCoalgebra` has object `Lf` and structure square `(1,l) : Lf ⟶ LLf`. Its square equation is the first triangle, and its counit equation has components `1 ≫ 1 = 1` and `l ≫ p_{Lf} = 1`. This is a section `(1,l)` of the copoint, with no second law.

For the second factor, the self-square has top `𝟙_{Ef}`, left `i_{Rf}`, right `p_f`, and bottom `p_{Rf}`. Its lift `l : E(Rf) ⟶ Ef` satisfies

- `i_{Rf} ≫ l = 𝟙_{Ef}`;
- `l ≫ p_f = p_{Rf}`.

`secondFactorAlgebra` has object `Rf` and structure square `(l,1) : RRf ⟶ Rf`. Its square equation is the second triangle; its unit law is `(i_{Rf},1) ≫ (l,1) = (1,1)`. This is precisely the retraction `(l,1)` of the point.

The lift structures, underlying section/retraction, component equations, named coalgebra/algebra, object computation lemmas, and structure-component computation lemmas are all exposed as separate public declarations. Noncomputability comes only from choosing lifts from the WFS; it does not add a uniformity or accessibility hypothesis.

### Coalgebra plus algebra gives a lift

For arbitrary `A`, `B`, and `φ : A.obj ⟶ B.obj`,

```text
structuredLiftMap F A B φ = A.str.right ≫ F.Z.map φ ≫ B.str.left.
```

The endpoints are correct:

- `A.str.right : A.obj.right ⟶ F.Z.obj A.obj`;
- `F.Z.map φ : F.Z.obj A.obj ⟶ F.Z.obj B.obj`;
- `B.str.left : F.Z.obj B.obj ⟶ B.obj.left`.

Hence the composite has type `A.obj.right ⟶ B.obj.left`, as required for a diagonal.

The left triangle follows from

1. `A.obj.hom ≫ A.str.right = F.i.app A.obj`, using the structure square and the coalgebra's left component `A.str.left = 1`;
2. naturality of `F.i`, giving `i_A ≫ Z.map φ = φ.left ≫ i_B`;
3. `i_B ≫ B.str.left = 1`, the left component of the algebra unit law.

The right triangle follows from

1. `B.str.left ≫ B.obj.hom = F.p.app B.obj`, using the structure square and `B.str.right = 1`;
2. naturality of `F.p`, giving `Z.map φ ≫ p_B = p_A ≫ φ.right`;
3. `A.str.right ≫ p_A = 1`, the right component of the coalgebra counit law.

Thus both `structuredLiftMap_fac_left` and `structuredLiftMap_fac_right` have the claimed endpoints and triangular equations. The candidate's helpers are correctly namespaced: `CopointedEndofunctor.Coalgebra.str_left`, `str_right_copoint`, and `hom_str_right` are distinct from `PointedEndofunctor.Algebra.str_right`, `point_str_left`, and `str_left_hom`. No globally generic `str_left` assumption is being made.

`structuredLift` packages the map and both triangles into `Arrow.LiftStruct φ`; `structuredLift_l`, `structuredLift_fac_left`, and `structuredLift_fac_right` expose its computation and eliminators. `hasLiftingProperty_of_coalgebra_algebra` uses these for every square.

### Retract transport and WFS assembly

Given `hf : RetractArrow i (F.i.app f)` and `hg : RetractArrow p (F.p.app g)`, the candidate first gets lifting of `i_f` against `p_g`, then uses `hg.rightLiftingProperty` to replace the right map by its retract `p`, and `hf.leftLiftingProperty` to replace the left map by its retract `i`. The orientations agree with the pinned Mathlib retract/lifting API. These local lifting arguments are packaged data, not hidden WFS assumptions.

Finally, `isWeakFactorizationSystem_realized` combines:

1. factorization by `realizedData`;
2. the two proved retract-stability instances;
3. lifting between arbitrary members of the realized classes.

It then applies `IsWeakFactorizationSystem.mk'`, which proves the two orthogonality class equations by Mathlib's retract argument. No AWFS coherence is needed.

### Class identities and uniqueness

Under `[IsWeakFactorizationSystem L R]`, `leftRetracts_eq_of_wfs` proves both inclusions:

- A retract of `i_g` lies in `R.llp = L`, because `i_g ∈ L = R.llp` and lifting classes are retract-stable.
- If `f ∈ L`, then `f` lifts against its own `p_f`; `RetractArrow.ofLeftLiftingProperty F.fac_app` exhibits `f` as a retract of `i_f`.

`rightRetracts_eq_of_wfs` is the dual argument using `L.rlp = R` and `RetractArrow.ofRightLiftingProperty`. These proofs establish actual necessity of both class identities, not merely that the hypotheses happened to be used in a proof.

Consequently, if the same `F` is WFS-compatible factorization data for both `(L,R)` and `(L',R')`, then

```text
L = leftRetracts F = L',   R = rightRetracts F = R'.
```

So footnote 3's uniqueness really is proved through the retract argument: uniqueness of the WFS classes for fixed `F`, not uniqueness of `F`, of lifts, or of cloven structures. Conversely, the two identities together with the two cloven conditions are sufficient by reduction to the realized-class theorem. The candidate does not advertise the identities alone as a lifting theorem.

## 4. Rejected broad formulation and identity-left counterexample

**Rejected formulation:** for arbitrary enclosing `L,R`,

```text
IsWeakFactorizationSystem L R ↔
  HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F.
```

This is false. Take `C = Type`, `L = R = ⊤`, and the identity-left functorial factorization

- `Z = Arrow.leftFunc`, so `Ef` is the domain of `f`;
- `i = 𝟙`, so `i_f = 𝟙` on that domain;
- `p = Arrow.leftToRight`, so `p_f = f`;
- `fac` is the identity-composition equation, and `hi`, `hp` are trivial for `⊤`.

This is not a vacuous instance: every map visibly factors as `𝟙 ≫ f`.

For every `f`, `Lf` is the identity on its domain and `LLf` is that same identity. The copoint at `Lf` is `(1,1)`. The identity square `(1,1)` is therefore a coalgebra structure on the exact object `Lf`. Likewise `Rf = f`, `RRf = f`, and the point at `Rf` is `(1,1)` with the appropriate domain and codomain identities. The identity square on `f` is an algebra structure on the exact object `Rf`. Hence **both** cloven predicates hold, with explicit identity structures everywhere.

Nevertheless `⊤,⊤` is not a WFS on `Type`. Let `e : Empty ⟶ Bool` be the unique map. The square

```text
 Empty ----id----> Empty
   |                |
   e                e
   |                |
   v                v
 Bool -----id-----> Bool
```

commutes. A self-lift for `e` in this square would in particular give a map `Bool ⟶ Empty`, which does not exist. Thus `e` does not have the required self-lifting property, although it belongs to both top classes. This directly refutes the broad backward implication; it is not an argument that its hypotheses are empty.

The same example also explains the correction. Here `rightRetracts F = ⊤`, since every `f` is itself `Rf`. But `leftRetracts F` is exactly the class of isomorphisms: identities are isomorphisms, isomorphisms are stable under arrow retracts, and any isomorphism is an arrow-retract of the identity on its domain. Therefore `leftRetracts F = ⊤` is the failing class identity in the `⊤,⊤` enclosing presentation. The dual identity-right factorization interchanges the roles of the two class identities.

## 5. Non-vacuity is a different use of the same factorization

With the correct realized enclosing classes `(isomorphisms, all maps)`, identity-left factorization gives a genuine WFS: every map factors as `𝟙 ≫ f`, every isomorphism has the left lifting property against every map, and the two classes are the usual orthogonal classes. Its coalgebra/algebra hypotheses are inhabited by the identities just described.

For the visible map `Bool ⟶ PUnit` in `Type 0`, the intermediate object is `Bool`, the first factor is `id_Bool : Bool ⟶ Bool`, and the second factor is the original map `Bool ⟶ PUnit`. This witnesses the realized WFS `(isomorphisms, all maps)`, **not** the failing enclosing pair `(⊤,⊤)`.

No surjective/injective range-factorization instance is needed for this witness. The range subtype computations in the direct `Factorization.lean` source concern that other factorization and do not supply a pinned WFS instance for it in the inspected sources. The candidate itself contains no named identity-left concrete example; the explicit witness above is therefore a precise non-vacuity/roadmap-check deferral, not a missing hypothesis or a hole in either equivalence.

## 6. Q3 scope, independence, and declined questions

- **Necessary:** WFS on `L,R` implies both class identities by the retract arguments, and implies both fixed-object cloven predicates by the two self-lifts.
- **Sufficient as corrected:** both identities **and** both cloven predicates imply WFS on `L,R`.
- **Unique:** the WFS classes compatible with a fixed factorization are unique, as shown above. Nothing stronger is claimed.
- **Not assumed:** local presentability, accessibility of `Z`, smallness, a generating set, a uniform functor choosing structures, or quantification over arbitrary coalgebras/algebras in the cloven predicates.
- **Not hidden:** the WFS instance used to construct self-lifts occurs only in the WFS-to-cloven direction. The cloven-to-WFS direction uses only its stated structures, retract transports, and factorization.
- **Declined:** independence of the first- and second-structure conditions, independence/minimality of the cloven conjuncts in the forward WFS construction, and any claim that a hypothesis is unnecessary merely because a particular proof does not use it. No such minimality conclusion is drawn here.

## 7. Public API, binders, namespaces, placement, and documentation

All candidate declarations occur under `public section`. The principal namespace is consistently `CategoryTheory.MorphismProperty.FunctorialFactorizationData`; its four namespace blocks do not change the meaning or visibility of declarations. The component helpers are in the two nested raw-structure namespaces. There are no private or scoped substitutes for the target declarations.

The section binders are uniform: `C` and its category instance are implicit, `L,R` are implicit properties occurring in `F`'s type, and `F` is explicit. WFS is an explicit instance hypothesis only on the declarations that need it. The arbitrary arrows, structures, and square `φ` are explicit where their computational API requires them. No universe or accessibility quantifier is left implicit in the mathematical interpretation.

The public API is sufficient at the source level for downstream use:

- Classes: `mem_leftRetracts_iff`, `mem_rightRetracts_iff`, retract introduction lemmas, factor-membership witnesses, and stability instances.
- Predicates: `hasFirstFactorCoalgebra_of`, `exists_coalgebra_obj`, `hasSecondFactorAlgebra_of`, and `exists_algebra_obj` preserve the exact object equalities.
- Lifts: named `structuredLiftMap` and `structuredLift`, with map computation and both triangle eliminators.
- WFS-induced structures: named lift structures, section/retraction, component equations, named `firstFactorCoalgebra` and `secondFactorAlgebra`, and object/structure-component computation lemmas.
- Existence packaging: `hasFirstFactorCoalgebra_of_wfs` and `hasSecondFactorAlgebra_of_wfs` come after, and refer to, those named constructions rather than hiding them in an existential proof.
- Final theorems: both class-identification lemmas, the realized WFS constructor, the arbitrary-enclosing-class equivalence, and the realized-class GKR equivalence are separately named.

Anonymous downstream `example`s would not be target declarations and are not required to identify these public APIs. No global-instance failure or synthesis workaround is asserted in this semantic audit.

The definitions are placed appropriately: generic functorial-factorization endofunctors remain in `Factorization.lean`, generic one-law pointed/copointed structures remain in `Endofunctor/Pointed.lean`, and realization-specific retract classes, lifts, and equivalences are in this module. The candidate reuses Mathlib's WFS `mk'`, lifting-class stability, and retract-argument constructors instead of duplicating those computations. It adds no AWFS coherence, so `structuredLift` remains applicable to later raw cloven-map work without claiming naturality or monad laws that have not been established. The candidate itself contains no declarations for unrelated roadmap targets; preservation of files outside the permitted inspection set is not assessed, and no source file was changed.

The docstrings accurately distinguish realized classes from arbitrary enclosing classes and specifically record why the identities are necessary. Within the inspected pinned files, these realization theorems are not duplicated; the direct `Factorization.lean` documentation explicitly defers realization to this target. No external live-PR or other duplicate search was performed.

One non-semantic maintenance caveat: several proofs use bare `change` to expose definitional component forms. Their mathematical reductions are the ones checked above, but if the repository applies the “document every change/unfold” rule textually, those steps should receive the corresponding component-API rewrite or a specific comment in a later source revision. That is not an alteration to any statement or hypothesis.

## Final assessment

The source-faithful target is `isWeakFactorizationSystem_realized_iff`; `isWeakFactorizationSystem_iff_realization` is the correct arbitrary-enclosing-class companion. The candidate does not encode the false broad equivalence, does not confuse realization with vacuity, and does not weaken the fixed-object cloven conditions. Its mathematical content is suitable for integration on this independent reading, subject to the coordinator's separate compilation/scoped-verification responsibilities and the explicitly deferred concrete non-vacuity check.
