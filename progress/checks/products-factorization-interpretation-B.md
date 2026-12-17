# Direction B: adversarial mathematical reconstruction

## Scope and basis

I read the literal final source of only:

- `TauCeti/CategoryTheory/Presentable/Pi.lean` (SHA-256 `99fa013a8ae9448593fa49a5f799d4eb32cb1c14c700393a67d7f7331265dbbe`);
- `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` (SHA-256 `594b3655129f99f4276e2960a744eb0658d74ac46239fe0a140ae26c5a2aaff9`).

For definitions I consulted current Mathlib source, principally `Presentable/Basic.lean`, `LocallyPresentable.lean`, `CardinalFilteredPresentation.lean`, `IsCardinalFiltered.lean`, `Type.lean`, `Limits/Pi.lean`, `SmallObject/Basic.lean`, `SmallObject/Construction.lean`, `SmallObject/IsCardinalForSmallObjectArgument.lean`, `MorphismProperty/{Basic,IsSmall,Factorization}.lean`, and `SetTheory/Cardinal/HasCardinalLT.lean`. These hashes identify source text, not a build artifact. I did not compile, elaborate, edit source, or independently check any proof with Lean. The verdicts below are about ordinary mathematical meaning and literal binder/content fidelity.

## AL 1.1.3: independent semantic verdict — faithful, with documentation corrections noted below

### `(a) isCardinalAccessibleCategory_pi`

The conclusion is literally `IsCardinalAccessibleCategory (∀ i, C i) κ`, under exactly the displayed `[Fact κ.IsRegular]`, `hI : HasCardinalLT I κ`, and `[∀ i, IsCardinalAccessibleCategory (C i) κ]`, in addition to the ambient family/category parameters. There is no finite-index, nondependent-family, single-universe, or extra-cardinal restriction. The index type and component object/hom universes remain independent.

The construction supplies the parts of Mathlib's definition rather than assuming them again:

- Component accessibility supplies component `κ`-filtered colimits. `Pi.hasColimitOfHasColimitCompEval` assembles their component colimit cocones, so product filtered-colimit existence is proved, not added as a premise.
- `hI.small` gives `Small.{w} I`; together with component local smallness it gives product local smallness. This is the correct universe for `HasCardinalFilteredGenerator`.
- Chosen small component generators `Q i` yield `Pi.generator Q`, and `Pi.smallGenerator` gives smallness. Its indexing type is `∀ i, Subtype (Q i)`, so smallness follows from small `I` and small `Q i`; `Small` then implies the essential smallness required by accessibility.
- `isCardinalFilteredGenerator_piGenerator` supplies the filtered-generator condition. Its diagram index is `∀ i, J i`. Mathlib's `isCardinalFiltered_pi` proves `κ`-filteredness componentwise for an arbitrary product index; it does **not** impose a backwards cardinal bound on each `J i`. Smallness of the whole product index is derived separately from `Small I` and the `w`-small `J i`.

### `(b) isCardinalPresentable_pi_iff`

The literal conclusion is the intended equivalence, with `X` outside the iff and `∀ i` only on the right. It has no hypotheses beyond those in `(a)`.

The forward mathematical argument (componentwise presentable implies product presentable) uses `IsCardinalFiltered.max j hI` and `wideSpan a hI`. Here `hI` bounds the **number of components**, hence the number of chosen factorization/equalization stages; this is the correct use of `< κ`. Component colimit cocones are obtained from a product colimit using the public component API, not by asserting that evaluation creates colimits.

The reverse implication is not an evaluator-preservation shortcut. For the filtered generator `P` of componentwise presentable families, `hP.isPresentable_eq_retractClosure` presents a presentable product as a retract of some `Y` satisfying `P`. Mapping that retract by `Pi.eval C i` makes `X i` a retract of `Y i`; closure of component presentability under retracts finishes. Thus all components are recovered genuinely.

### Public Pi API and non-vacuity

- `Pi.generator Q` is `ObjectProperty.ofObj` of `x ↦ fun i => (x i).val`, where `x : ∀ i, Subtype (Q i)`. It is literally the image of the product of representative subtypes, not an iso-closure or an arbitrary componentwise predicate.
- `Pi.mem_generator_iff` gives both elimination and introduction: membership iff there is such an `x` with `(fun i => (x i).val) = X`. `smallGenerator` is a public instance. The cocone constructors, component cocone, colimit assembly, evaluation-of-colimit lemma, and colimit-existence theorem are public and have the expected pointwise semantics.
- The `TypeExamples` example really uses `ℕ → Type w` and `Cardinal.aleph.{w} 1` for both conjuncts. It identifies component presentability with `HasCardinalLT (X n) (aleph 1)`. Countable `ℕ` is strictly `ℵ₁`-small; this is not a finite-only or vacuous instance.

### Required `ℵ₀` counterexample: mathematically valid and correctly scoped

For `A : HasCardinalLT.Set ℕ ℵ₀`, `A` is a finite subset. At coordinate `n`, the diagram object is the subtype of `PUnit` constrained by `n ∈ A`; hence it is singleton when `n ∈ A` and empty otherwise. The cocone point is the constant singleton family.

For each fixed `n`, the stages with `n ∈ A` are cofinal (indeed `{n}` is one such stage), and after that stage the types and transition maps are singleton/identity. The filtered component colimit is therefore singleton. `Pi.isColimitCoconeOfComponents` gives the full singleton family as product colimit. There is no hidden dependence on a uniform finite support for the whole family: the support is allowed to vary with the coordinate and stage, which is exactly why componentwise formation of the colimit works.

If the constant singleton family were finitely presentable, its identity would factor through some finite stage `A`. The first map would then send the singleton in every coordinate into the stage-`A` subtype. Choosing `n ∉ A` makes that target empty, a contradiction. This is the source's actual contradiction and does not require an element outside all supports.

This counterexample shows that the index bound cannot simply be deleted from the **componentwise-presentability equivalence**, even in `Type`. It does **not** show that an unbounded product cannot be accessible, and I make no such claim for `(a)`.

**Q3 deferrals for the other AL premises.** Neither the source nor this audit supplies a counterexample to necessity of component accessibility, component filtered-colimit existence in helper statements, or regularity. I explicitly decline those necessity questions; they are sufficient hypotheses in this construction. Regularity is also built into the current `IsCardinalAccessibleCategory`/`IsCardinalPresentable` API. No necessity claim should be inferred from the proof's use of these assumptions.

## WFS 2.1.3: independent semantic verdict — faithful

### 1. Named data

`MorphismProperty.llp_rlpFactorizationData I` is a public `noncomputable def` whose type is exactly

`FunctorialFactorizationData I.rlp.llp I.rlp`,

with only `[IsLocallyPresentable.{w} C]` and `[I.IsSmall.{w}]` beyond the ambient category. Its body installs small-object instances locally and returns the actual `SmallObject.functorialFactorizationData I I.smallObjectκ`. Thus `llp_rlp` means `I.rlp.llp`, and the named data precede the existence corollary. No arbitrary replacement factorization is chosen.

Mathlib's definition makes the middle object `((iteration I κ).obj (Arrow.mk f)).left`. The source's subsequent `change` to `iteration I I.smallObjectκ ⋙ Arrow.leftFunc` therefore describes the genuine small-object middle functor, not merely `Arrow C` or an approximation.

### 2. Cardinal-specific helper and `llp_rlpFactorizationData_Z_isAccessible`

The helper has existential scope `∃ κ' (_ : Fact κ'.IsRegular), Z.IsCardinalAccessible κ'`. The final theorem concludes `Z.IsAccessible.{w}`, which by Mathlib means existence of a regular cardinal at which filtered colimits are **preserved**, not created. The theorem derives the class from the cardinal-specific helper.

The uniform cardinal is constructed internally. Starting with local presentability, the proof chooses a cardinal for accessibility of `C`; for every morphism in `I.toSet`, it chooses one making that object presentable. It applies small-family uniformization to the sum family consisting of **both left and right endpoints**, then chooses a regular sharply-larger cardinal. There is no assertion that this `κ'` equals `I.smallObjectκ`, and no needed or claimed `κ' ≥ I.smallObjectκ`.

At that uniform `κ'`:

- `cellCoproduct` is a coproduct of representable copowers. The two endpoint presentability assumptions make each arrow representable accessible, and the generic pointwise-colimit theorem gives accessibility.
- `cellCoproductIso : cellCoproduct f X ≅ squareCoproduct f X` is correctly oriented. Its hom sends the injection indexed by `(i,h)` to the injection at `squaresEquiv f π ⟨i,h⟩`; accessibility is transferred from `cellCoproduct` to `squareCoproduct`, not conversely.
- The one-step middle functor is the pointwise pushout of `squareCoproductTop : squareCoproduct A ⟶ Arrow.leftFunc` and `squareCoproductLeft : squareCoproduct A ⟶ squareCoproduct B`, with legs `oneStepInl` and `oneStepInr`. This matches Mathlib's `functorObjTop`, `functorObjLeft`, `ιFunctorObj`, and `ρFunctorObj` pushout exactly.
- Accessibility of `functor f ⋙ Arrow.leftFunc` is supplemented by a separate proof for the full `functor f`: the right projection is the original right cocone, whose colimit is preserved by `Arrow.rightFunc`. This is not a left-projection-only induction.

The iteration argument covers all three cases with the correct natural-isomorphism directions: identity at the minimum, composition of the previous **full arrow endofunctor** with `functor I.homFamily` at a successor, and the pointwise colimit of earlier full endofunctors at a limit. The full iteration is then shown accessible, with composition by `Arrow.leftFunc` only afterward.

For sizing, `κ` and `κ'` lie in universe `w`; `κ.ord.ToType` is the iteration shape. The proof has the `w`-sized colimits needed for functor-category and arrow-category colimits, and square/coproduct indices are shrunk using smallness of `I` and local smallness. `[HasColimitsOfSize.{w,w} C]` occurs on internal helper sections, not as an extra premise of any final target. Local presentability supplies the required cocompleteness internally. No stability-under-coproducts, accessibility-of-the-morphism-class, or additional uniform-cardinal premise appears.

### 3. `exists_llp_rlpFactorizationData_isAccessibleZ`

Its conclusion is literally `∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsAccessible.{w}`. The proof is the direct pair of the named data and its accessibility theorem, with no reshuffling of quantifiers or changed factorization classes.

### Empty-to-unit example and deferred optional computation

`emptyToUnitMorphismProperty` is `ofHoms` over a `PUnit` index of the unique evident map `PEmpty.{w+1} ⟶ PUnit.{w+1}` in `Type w`. Mathlib's inductive `ofHoms` contains precisely these generating arrows (expressed by arrow equality), without silently taking an iso-closure. The local instance unfolds this definition and invokes the generic `isSmall_ofHoms` instance.

The example applies the named-data accessibility theorem itself, so it is genuinely non-vacuous for this generator. It does not claim that the one-step middle object is `X ⊔ Y`. That optional one-step computation is not needed and is explicitly deferred here; no such formula is endorsed by this audit.

## Q3 countermodels for the two final WFS premises

These are complete ordinary mathematical countermodels to **necessity of the existential conclusion**, but they are not declarations in the Lean source and were not compiled by me. In particular, they do not claim that the named small-object def can be formed without its defining typeclass premises.

1. **Smallness is sufficient, not necessary.** Work in `Type u` and let `I = ⊤`, all maps. This is a proper class at the same universe (it includes the identity map of every type), so it is not `IsSmall.{u}`. Maps with RLP against all maps are precisely bijections: lifting against `∅ → 1` gives surjectivity and lifting against `2 → 1` gives injectivity; conversely a bijection lifts uniquely against every square. Every map has LLP against bijections, so `I.rlp.llp = ⊤`. Factor `f : X → Y` as `f ≫ id_Y`. The first map is in `I.rlp.llp`, the second in `I.rlp`, and the middle object is `Arrow.rightFunc.obj (Arrow.mk f) = Y`. This assignment is functorial, and `Arrow.rightFunc` on `Type u` preserves pointwise colimits, hence is accessible. Local presentability of `Type u` still holds; only smallness fails.

2. **Local presentability is sufficient, not necessary.** Let `C` be the empty category and `I = ⊥`. Then `Arrow C` is empty. The empty/identity middle functor, empty natural transformations, and vacuous `hi`, `hp` fields give functorial factorization data for the vacuous lifting classes. The middle functor is accessible because there are no diagrams from a nonempty filtered index category to the empty category. Yet `C` has no initial object, so it is not cocomplete and cannot be locally presentable.

No necessity claim is made for helper-only premises such as a common presentability cardinal, endpoint presentability, `HasColimitsOfSize`, or regularity of iteration cardinals. Their use in this sufficient construction is not a Q3 necessity proof.

## Explicit issue list and maintenance notes

### Statement-level issues

No extra or missing final hypotheses, weakened conclusions, wrong lifting/coproduct directions, altered quantifier order, hidden final typeclass premises, non-dependent/finite-only restrictions, or unusable final definitions were found in the five principal targets or the cardinal-specific WFS helper. The three WFS final results each have their own coherent statement, and the two AL obligations are both present.

### Documentation precision issues (not changes to the proved propositions)

1. The docstring for `isCardinalPresentable_pi_of_forall` omits the essential index bound and component filtered-colimit hypotheses. Read without the signature, “a family ... is presentable if all ... components are presentable” is false, as the included `ℵ₀` example shows. The docstring should say “in a `<κ`-indexed product with component `κ`-filtered colimits”.
2. The docstring for `isCardinalFilteredGenerator_piGenerator` calls the conclusion a “small filtered generator”, but this theorem concludes only `IsCardinalFilteredGenerator` and has no smallness hypotheses on `Q`. Smallness is a separate fact: `Pi.smallGenerator` requires `[Small.{w} I]` and `[∀ i, ObjectProperty.Small.{w} (Q i)]`. The wording should distinguish these two results and also mention the index/filtered-colimit hypotheses.
3. The named `llp_rlpFactorizationData` docstring should explicitly include smallness of `I`, not only local presentability; the existential corollary's docstring does state both.

### Existing-Mathlib/canonical-home check

Mathlib already has `CategoryTheory.pi.coconeCompEval`, `coconeOfCoconeCompEval`, `coconeOfCoconeEvalIsColimit`, and `hasColimit_of_hasColimit_comp_eval`. The TauCeti `Pi` versions recreate this API with more independent universe parameters and publicly expose it. I found no semantic discrepancy, but duplication versus upstream generalization is a maintenance concern, not a new theorem hypothesis. Likewise `SmallObject.Functor.isCardinalAccessible_colimit` is a generic public helper whose own docstring names `Mathlib.CategoryTheory.Presentable.Basic` as a candidate home; its placement in the small-object module is a canonical-home concern only.

These documentation/placement observations do not alter the faithful mathematical verdicts above and must not be confused with independent proof or integration-build verification.
