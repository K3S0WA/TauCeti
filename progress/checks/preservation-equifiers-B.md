# Ordinary-mathematical interpretation: equifiers and accessible small-object factorization

## Verdict and scope

**Verdict: semantically faithful to the supplied AL §1.2.1 and WFS §2.1.4 targets, including the retained §2.1.3 statements, with the documentation and helper-scope qualifications below.** I found no false endpoint equivalence, wrong component orientation, added final-target accessibility/class binder, substituted existential for the named-data theorem, or replacement of preservation by creation.

This conclusion is based on the literal current source of the three designated modules and the relevant current project-local Mathlib source. It is an ordinary-mathematical audit, not a compilation, proof validation, repository-verification, or roadmap-history claim. No build was run.

## 1. AL §1.2.1: what the definitions mean

### 1.1 Bare carriers and binders

For categories `K` and `L`, functors `F G : K ⥤ L`, and natural transformations `φ ψ : F ⟶ G`, the actual carrier is

$$
  X \longmapsto (\varphi_X = \psi_X : F(X)\longrightarrow G(X)).
$$

For an arbitrary `ι : Type t`, arbitrary families of functors `Fᵢ,Gᵢ : K ⥤ L`, and dependent families `φᵢ ψᵢ : Fᵢ ⟶ Gᵢ`, it is

$$
  X \longmapsto \forall i:\iota,\quad (\varphi_i)_X=(\psi_i)_X .
$$

Thus a joint equifier is the intersection of the individual equifiers, with a potentially different parallel functor pair at each index. Empty indexing gives the universal property, and constant singleton indexing gives the single equation. There is no `[Small ι]`, cardinal bound, universe restriction to one fixed index universe, equalizer of categories, or extra predicate on morphisms. The index universe `t` is genuinely a parameter of the bare definition.

The public membership/introduction/elimination lemmas state exactly these equations:

- `mem_equifier_iff` is `equifier φ ψ X ↔ φ.app X = ψ.app X`;
- `mem_equifier` takes that equation, and `eq_of_mem_equifier` extracts it;
- `mem_jointEquifier_iff` is `jointEquifier φ ψ X ↔ ∀ i, (φ i).app X = (ψ i).app X`;
- `mem_jointEquifier` and `app_eq_of_mem_jointEquifier` introduce and eliminate the family, with elimination at a supplied `i`.

The equation direction is consistently `φ = ψ`, with `X` as the component object. `equifier_self` and `jointEquifier_self` prove equality with `⊤`, not merely inclusion in one direction. `jointEquifier_unit` first restricts a Unit-indexed family proof at `()`, and in the reverse direction manufactures every (necessarily unique) Unit index from the single component equation. These are the intended orientations.

### 1.2 Full subcategory and inclusion

`ObjectProperty.FullSubcategory` has objects `(X,h)` with `h` a proof of the property. Its category structure is induced from `K`; a morphism `(X,h) ⟶ (Y,k)` is just an underlying `K`-morphism `X ⟶ Y`. `ObjectProperty.homMk` introduces such a morphism, its underlying map is definitionally that morphism, and `ObjectProperty.ι` is fully faithful. Consequently the equifier modules add no equivariance condition to morphisms.

Two qualifications prevent a common overreading:

- The given `φ,ψ` are still natural transformations, so their own naturality is part of their input data. “No extra equivariance” means no new condition on morphisms of the full subcategory.
- In an already structured ambient category, its own morphisms retain their defining laws. In the endofunctor-algebra example, an ambient algebra morphism already commutes with the structure maps; that is not an additional condition introduced by the equifier.

### 1.3 Identity and fixed-point witnesses

For `F=G=𝟭 K` and `φ=ψ=𝟙`, every component is the identity and reflexivity gives membership for every object. The source also checks that inclusion sends the subcategory object built from an original `X` back to `X`. This is a real non-vacuity witness, rather than only an `Iff.rfl` about an uninhabited predicate.

For `A : Endofunctor.Algebra (𝟭 (Type u))`, write `s=A.str : A.a ⟶ A.a`. The forgetful functor sends an algebra to its carrier and an algebra morphism to its underlying function. The inline transformation `U ⟶ U`, where `U` is that forgetful functor, has component `s` at `A`. Its naturality at an algebra morphism `f:A ⟶ B` is precisely

$$
  s_B\circ U(f)=U(f)\circ s_A,
$$

which is `Endofunctor.Algebra.Hom.h` for the identity endofunctor. It is a natural transformation of underlying functions; it does not demand equality of algebra objects or pointwise equality in the category of algebras.

The other transformation is the identity on `U`, whose component at `A` is the identity endomorphism of `A.a`. Therefore membership says exactly `s=𝟙 A.a`. In `Type u`, function extensionality makes this equivalent to

$$
  \forall x:A.a,\quad s(x)=x.
$$

The source’s forward direction applies equality of functions at `x` and simplifies the identity function; the reverse direction proves function equality by extensionality. The `change` step merely exposes these Type morphisms as functions and the identity component as the identity function.

Semantically, the full subcategory classifies those algebras whose given endomorphism is the identity. It is not a functor that replaces an arbitrary `s` by the subset `Fix(s)`, nor an assertion that two categories are equal. Identity algebras make the property nonempty even though a particular nonidentity endomorphism may have no fixed points.

### 1.4 Deferrals and duplicate check

No repleteness, limit/colimit-closure, presentability, or accessibility conclusion is proved or asserted as a theorem. The index-independent definitions do not acquire any such premise indirectly through a class binder.

A search of the current Mathlib category-theory source found no direct `ObjectProperty` equifier/equalizer implementation with these carriers. `NatTrans.Equifibered` is instead the condition that the naturality square for every morphism in the diagram is a pullback; it is unrelated. The various ordinary limit equalizers and `Subfunctor.equalizer` also are not this object property.

**Minor documentation issue:** the module docstring explicitly says that repleteness, limit/colimit closure, and accessibility are not asserted, but omits the word “presentability.” No presentability claim appears in the source, so this does not change the mathematical definitions or verdict. If every deferred subject must be named explicitly, add “presentability” to that sentence.

## 2. WFS §2.1.4: literal final meaning

Fix `C`, a morphism class `I`, local presentability at universe `w`, `I.IsSmall.{w}`, a regular `κ : Cardinal.{w}`, and separate instances

$$
  \forall f\in I,\quad X_f\text{ and }Y_f\text{ are }\kappa\text{-presentable},
$$

where `f:X_f ⟶ Y_f`. These are two endpoint assumptions, not an assumption that `f` is presentable only on the left, nor a hidden global premise that every object of `C` is presentable at this fixed `κ`.

`llpRlpFactorizationData I` is the small-object functorial factorization for `(I.rlp.llp,I.rlp)`, using Mathlib’s independently chosen `I.smallObjectκ` as iteration cardinal. Its middle functor is, after unfolding the object-wise packaging,

$$
  Z=\operatorname{iteration}(I,I.smallObjectκ)\;⥼\;\mathrm{Arrow.leftFunc}.
$$

The three new final statements have the following ordinary meanings:

1. `llp_rlpFactorizationData_Z_isCardinalAccessible` says that this **named `Z`** preserves colimits of every small-at-`w` `κ`-filtered shape.
2. `exists_llp_rlpFactorizationData_isCardinalAccessibleZ` asserts exactly
   $$
   \exists F:\mathrm{FunctorialFactorizationData}(I.rlp.llp,I.rlp),
       F.Z\text{ is }\kappa\text{-accessible},
   $$
   and the witness pair is the named data together with theorem (1).
3. `llp_rlpFactorizationData_Z_preservesFilteredColimitsOfSize` specializes both endpoint assumptions to `ℵ₀` and proves `PreservesFilteredColimitsOfSize.{w,w}` of the same named `Z`.

In current Mathlib, `PreservesColimit D Z` means every colimit cocone over `D` is mapped to a colimit cocone. `PreservesFilteredColimitsOfSize.{w,w}` quantifies over ordinary filtered `J : Type w` with `Category.{w} J`. It is preservation, not creation, reflection, or preservation of arbitrary unfiltered/all-universe colimits.

The `rw [← Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]` step changes the goal from the right side of that iff to its left side, `IsFinitelyAccessible`; theorem (1) at `Cardinal.aleph0` then applies. At `ℵ₀`, Mathlib’s `isCardinalFiltered_aleph0_iff` is exactly the conversion between the two forms. The rewrite direction is therefore the intended one.

Local presentability supplies `HasColimitsOfSize.{w,w} C` and `LocallySmall.{w} C`, and these imply the κ-filtered-colimit existence used by the comma lemmas. The final signatures do not retain binders for `IsCardinalAccessibleCategory C κ`, global Arrow-category accessibility, an extra `HasCardinalFilteredColimits` on the conclusion, a second order-bottom, coproduct or class accessibility, a uniform-cardinality condition equating `κ` with `I.smallObjectκ`, or an additional explicit `HasSmallObjectArgument` premise. The constructor locally **uses** `HasSmallObjectArgument` and its chosen regular/order-bottom data; that construction dependency remains relevant to Q3 and is not the same as an extra final binder.

## 3. Reconstruction of the accessibility argument

### 3.1 Generator arrows and one-step pushout

For a generating arrow `fᵢ:Aᵢ ⟶ Bᵢ`, current Mathlib’s direct `Comma.isCardinalPresentable_mk`, specialized to both comma functors `𝟭 C`, gives κ-presentability of `Arrow.mk fᵢ`. Its actual inputs reduce to regularity, κ-filtered-colimit existence in `C`, presentability of both endpoints, and automatic accessibility/presentability-preservation of the identity functor. It does not need global accessibility of `C`. The surrounding section also carries local smallness, used by the shrink-representable development.

Consequently each shrunk covariant representable

$$
  \pi\longmapsto \operatorname{Hom}_{\operatorname{Arrow}C}(f_i,\pi)
$$

is κ-accessible. The relevant representable maps squares by postcomposition. The copower functor `sigmaConst.obj X` preserves colimits, so composing it with such a representable is accessible.

For an arrow `π:X ⟶ S`, the two `squareCoproduct` values are the coproducts of `Aᵢ` and `Bᵢ` over all generator indices and commutative squares from `fᵢ` to `π`. The `cellCoproductIso` is a natural isomorphism between the coproduct-of-accessible-functors presentation and this explicit square presentation; accessibility transfers across that natural isomorphism. It is not an invented equality between different colimits.

The one-step middle is the pointwise pushout

$$
  \coprod_{i,\mathrm{squares}} B_i
    \;\sqcup_{\coprod_{i,\mathrm{squares}} A_i}\; X .
$$

The span has three accessible vertices: the source square coproduct, `Arrow.leftFunc`, and the target square coproduct. The generic pointwise-colimit accessibility result therefore makes `functor f ⋙ Arrow.leftFunc` κ-accessible.

The proof also establishes accessibility of the **whole one-step arrow endofunctor**, not just its left projection. For a cocone whose left and right projections are colimits, `Comma.fstSndJointlyReflectColimit` reflects colimits into the arrow category. After the one-step map, the left projection is a colimit by the pushout argument. The right projection is a colimit because `Arrow.rightFunc` is accessible and one-step leaves the original target unchanged. The necessary `change` step in the right branch exposes exactly this definitional fact. Joint reflection here is a proof device; no creation theorem is claimed.

### 3.2 Generic pointwise-colimit lemma

`AccessibleColimits.lean` proves that a pointwise colimit of κ-accessible functors is accessible. Given a κ-filtered diagram `G:J ⟶ D`, preservation by every vertex functor commutes each vertex with `colim G`; Fubini/interchange then compares `(colim F).obj (colim G)` with `colim (G ⋙ colimit F)`. The identified comparison morphism is the canonical `colimit.post`; its being an isomorphism yields preservation of an existing colimit cocone.

The generic lemmas explicitly require colimits of the pointwise shape in the target and `HasColimitsOfSize.{w,w}` in the target. Even the `of_isColimit` variant constructs and compares with the chosen `colimit F`, rather than proving the most general theorem using only the supplied cocone. These are helper-scope conditions, not hidden additions to the final WFS conclusions: in the applications, the target is `C` or `Arrow C`, and the available w-sized colimits supply them.

These lemmas concern canonical comparison maps and preservation of existing cocones. They neither create nor reflect all colimits, and they do not assert accessibility of the source or target **category**.

### 3.3 All three transfinite cases

Let `T` be the one-step arrow endofunctor, and let accessibility below mean accessibility at the independent output cardinal `κ` (called `κ'` in the iteration section). The induction on the iteration ordinal, whose own cardinal is `λ`, covers all cases:

- **Minimum.** The stage at bottom is naturally isomorphic to `𝟭 (Arrow C)` via `iterationFunctorObjBotIso`. The identity is κ-accessible, and accessibility transports along the natural isomorphism.
- **Successor.** `SuccStruct.ofNatTrans` has successor `G ↦ G ⋙ T`. Thus the successor stage is naturally isomorphic to full composition of the previous stage with `T`, not merely to its left projection. The induction hypothesis and one-step accessibility give accessibility of this composite.
- **Successor limit.** Well-order continuity presents the stage at `j` as the pointwise colimit over `Set.Iio j`. Every earlier stage is κ-accessible by the induction hypothesis, so the pointwise-colimit lemma gives accessibility at `j`.

The full iteration is then the pointwise colimit of the entire ordinal-indexed diagram, and the same colimit lemma applies. Only after proving accessibility of this full arrow endofunctor does `isCardinalAccessible_iterationCompLeft` compose it with the accessible left projection.

The relevant ordinal shapes and pointwise targets have the required w-sized colimits. No equality `κ=λ` is used: `λ` chooses the shape and one-step data of the iteration, while `κ` measures presentability of the generating endpoints and hence accessibility at every stage.

Finally, the final `change` steps expose `Z` as the iteration-left-projection composite. Mathlib’s `SmallObject.obj` is definitionally the left object of the iterated arrow and `objMap` is the left component of its map; the packaged `functorialFactorizationData.Z` is definitionally the same composite. This unfolding is necessary to apply the iteration theorem and does not introduce a comparison of the two cardinals.

## 4. Local comma instances and retained §2.1.3 results

The current Mathlib `Comma.fst` and `Comma.snd` accessibility instances require κ-filtered colimits in both source categories and accessibility of the first comma functor. With `F₁=F₂=𝟭 C`, both reduce to the local hypotheses actually available here. The separate stronger `Arrow.leftFunc/rightFunc` instances in Mathlib require `IsCardinalAccessibleCategory C κ`; those stronger instances are deliberately not used in the one-step and final left-projection arguments. Instead the source installs the weaker `Comma` instances locally. This does not invent a global Arrow instance or hide a new premise in a final statement.

A packaging qualification: `isCardinalPresentable_arrowMk` sits in a section also carrying `LocallySmall C`, although the direct comma presentability lemma itself needs only the filtered-colimit and endpoint conditions. That extra section premise is useful for the neighboring shrunk-representable result and entails no hidden final premise.

The three retained conclusions are still explicitly present and retain their named-data scope:

- `exists_isCardinalAccessible_llp_rlpFactorizationData_Z` gives a regular cardinal at which the named `Z` is accessible. To choose this cardinal, it legitimately uses a uniformization result for the small disjoint-union family of generator endpoints and local accessibility of `C`; that stronger category accessibility occurs inside the helper proof, not as a binder on the fixed-κ theorem.
- `llp_rlpFactorizationData_Z_isAccessible` derives existence-level accessibility of the same named `Z` from that result.
- `exists_llp_rlpFactorizationData_isAccessibleZ` uses the named data and the preceding theorem as its witness, yielding the exact `I.rlp.llp/I.rlp` existential rather than a merely anonymous or class-selected factorization.

The public technical definitions retain usable characteristic interfaces: the square coproduct has the two map equalities to Mathlib’s source/target constructions, the accessibility-friendly coproduct has component and injection descriptions through its isomorphism, the one-step pushout has its `IsColimit` witness, and `Functor.colimitPostIso` has `colimitPostIso_hom`. The named factorization and its accessibility statements precede their existence corollaries, as required.

The generic pointwise-colimit results live in the reusable `AccessibleColimits.lean` module. Searches of current Mathlib found no same-name or direct semantic duplicate of the new colimit-post interchange/accessibility lemmas or of the square-coproduct accessibility implementation. The one-step-specific constructions remain in the small-object module rather than duplicating an existing Arrow-accessibility namespace result.

## 5. Concrete empty-to-Unit non-vacuity

`emptyToUnitMorphismProperty` is `ofHoms` for a `PUnit`-indexed constant family whose one map is `PEmpty ⟶ PUnit` in `Type w`. Because `ofHoms` is the inductive property generated by the literal family (not its isomorphism closure), eliminating a member of `toSet` at its sole constructor exposes exactly this source and target. The case split does not silently extend presentability to unrelated arrows.

`PEmpty` and `PUnit` are finite. Current Mathlib identifies κ-presentability of a type with `HasCardinalLT` at κ, and every finite type has cardinality below `ℵ₀`; the two local endpoint instances therefore have valid ordinary-mathematical witnesses. `Type w` is locally presentable, and the generic `ofHoms` smallness instance applies to the small `PUnit` index, so all hypotheses of the named construction are met.

The source contains an `example` asserting ordinary `IsAccessible` of the named middle functor for this generator and a second `example` asserting the exact `PreservesFilteredColimitsOfSize.{w,w}` conclusion for the same named data. These are source-level non-vacuity checks: the examples are unnamed and the two endpoint instances are `local`, so they should not be mistaken for an exported reusable finiteness API.

The optional one-step formula `X ⊔ Y` is not formalized and the source says so. No such formula is used in this interpretation or verdict.

## 6. Q3 adversarial models and necessity discipline

### 6.1 Smallness is sufficient, not necessary, for the existential

Take `C=Type u` and `I=⊤`, all functions between all types in that fixed universe. This morphism class is not small at the same universe. The assignment `X ↦ 𝟙_X` injects the objects of `Type u` into `I.toSet`, since equality of these identity arrows implies equality of their sources. Thus smallness of `I.toSet` would make the universe’s full object type small, which it is not.

Ordinary lifting arguments compute the lifting classes. If `p` has RLP against every function, use the square with left map `p` itself and identity horizontal maps (in categorical notation, `𝟙 ≫ p=p ≫ 𝟙`). A lift in that square supplies both inverse equations, so `p` is a bijection. Conversely, every bijection has RLP against every function. Hence

$$
  I.rlp=\{\text{bijections}\}.
$$

Against a bijection `p:X\xrightarrow{\sim}Y`, every square with left map `i:A ⟶ B` has the required lift obtained by postcomposing its right leg with `p^{-1}`; the two triangle equations are immediate. Thus `I.rlp.llp=I=⊤`.

Factor each function `f:X ⟶ Y` as `f=f≫𝟙_Y`. The first factor belongs to `I=I.rlp.llp`, the second to the bijections `I.rlp`, the factorization can be made functorial with middle functor `Arrow.rightFunc`, and this middle functor preserves filtered colimits (indeed, pointwise arrow colimits make the target projection accessible). This gives an existential accessible middle factorization without `I.IsSmall`.

It does **not** evaluate `llpRlpFactorizationData I`: that named constructor genuinely requires the smallness instance to perform the chosen small-object construction.

### 6.2 Local presentability is sufficient, not necessary, for the existential

Let `C` be the empty category, with its necessarily empty `I`. `Arrow C` is empty. A `FunctorialFactorizationData` object exists with `Z` the unique functor from the empty arrow category: its natural transformations are unique and the factorization, left-class, and right-class conditions are vacuous. Its middle functor is κ-accessible for any regular κ, again vacuously, because there are no diagrams from a nonempty filtered index category into the empty source category to which a nontrivial preservation obligation could attach.

The empty category has no initial object and hence cannot satisfy the locally-presentable/cocomplete hypotheses used for the named construction. Nevertheless the existential statement is true. Smallness and the two quantified endpoint premises are themselves vacuous here. Again, this does not make the named small-object constructor evaluable without its local-presentability instance.

### 6.3 Endpoint assumptions and remaining necessity questions

No counterexample was established here showing that either the left or the right endpoint-presentability assumption is unnecessary for each fixed named-data conclusion. **Q3 necessity for those two retained premises is therefore explicitly declined.** They are sufficient assumptions of this proof and must not be described as necessary merely because they are used.

By contrast, the two models above answer only the distinct sufficiency-versus-necessity questions for smallness and local presentability in the **existential** statement. They do not transfer to the named constructor, and none of these models weakens its actual binders. The bare AL definitions are different: they have only their structural category inputs and arbitrary indices, so there is no retained smallness premise requiring a Q3 counterexample.

## 7. Consolidated issues and qualifications

1. **Definite minor docstring omission:** AL names repleteness, closure, and accessibility in its deferral sentence but not “presentability.” No presentability assertion occurs in code.
2. **Generic-helper scope:** the pointwise-colimit lemmas require explicit target-colimit hypotheses, including in the `of_isColimit` form. They are supplied in every current target application but are additional conditions on those helpers, not absent mathematical constants.
3. **Helper packaging:** direct arrow presentability is proved under local filtered-colimit conditions; its section also carries local smallness for the neighboring shrink development. No global base-category accessibility is needed for the fixed-κ final theorem.
4. **Preservation is not creation:** comma joint reflection and colimit-cocone arguments occur in proofs, but the public final conclusions only preserve the stated filtered colimits.
5. **Non-vacuity API status:** the Type/identity and empty-to-Unit checks are `example`s; the latter’s endpoint instances are local. They supply the intended ordinary-mathematical inhabited cases within the module rather than new downstream reusable theorems or independent compilation evidence.
6. **Fixed-point interpretation:** the AL example classifies identity-endomorphism algebras; it does not construct `Fix(s)` for arbitrary `s` or impose category-object equalities.
7. **Deferred optional result:** no one-step `X ⊔ Y` formula is asserted. Repleteness, closure, presentability, and accessibility of equifier full subcategories remain outside this module.
8. **Necessity discipline:** no necessity claim is made for left/right endpoint presentability; Q3 is declined there. Nonempty/alternative constructions in Q3 do not replace named constructor prerequisites.

Subject to these qualifications, the literal current modules express the intended ordinary mathematics without an identified semantic deviation.
