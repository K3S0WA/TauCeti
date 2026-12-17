# Independent interpretation — products-factorization-A

## Scope and verdict

I read the literal final source of `TauCeti/CategoryTheory/Presentable/Pi.lean` and
`TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`.  For definitions, I read the
relevant current Mathlib sources for presentability/accessibility, cardinal-filtered generators,
functorial factorizations, lifting properties, small morphism families, products of filtered
categories, colimits in functor/arrow categories, and the small-object construction and iteration.
I did not use roadmaps, progress records, prior reports, or another member's findings.  I made no
source edits and ran no Lean build or elaboration.

**Statement-fidelity verdict:** all five requested final declarations (two for AL 1.1.3 and three
for WFS 2.1.3) have the intended mathematical statements.  I found no extra or missing mathematical
premise, reversed implication, changed quantifier order, finite/constant-product restriction,
single-universe restriction, or `llp`/`rlp` swap in those statements.  The construction bodies also
implement the specified mathematical mechanisms.  Documentation/coverage corrections and explicit
Q3 deferrals are listed below; they are not silently counted as theorem-statement failures.

This is an ordinary-mathematical semantic audit, not independent proof, kernel, build, or repository
verification.  The word “pass” below concerns fidelity of the literal source statement and the
mathematical meaning of its construction.

## AL 1.1.3: products

### (a) `isCardinalAccessibleCategory_pi` — pass

The source has the following order and scope: an implicit `κ : Cardinal.{w}` with
`[Fact κ.IsRegular]`; implicit `I : Type t`, `C : I → Type u`, and
`[∀ i, Category.{v} (C i)]`; then the explicit argument `hI : HasCardinalLT I κ`; then
`[∀ i, IsCardinalAccessibleCategory (C i) κ]`.  Its conclusion is exactly

`IsCardinalAccessibleCategory (∀ i, C i) κ`.

Thus `hI` precedes the component-accessibility instance and bounds the **outer index**, not the
component diagram categories.  The universes `w,v,u,t` are independent.  There is no finite-index,
nondependent-family, or equal-universe premise.

The body derives, rather than posits, `HasCardinalFilteredColimits (∀ i, C i) κ`: component
colimits exist by component accessibility, and `Pi.hasColimitOfHasColimitCompEval` assembles them.
It chooses a small filtered generator `Q i` in each component, obtains `Small.{w} I` from `hI.small`,
and uses `Pi.generator Q`, `Pi.smallGenerator`, and
`isCardinalFilteredGenerator_piGenerator`.  No product filtered-colimit existence assumption occurs
in the final theorem.

### (b) `isCardinalPresentable_pi_iff` — pass

The binders occur in the same intended order, with `(X : ∀ i, C i)` after `hI` and the component
accessibility instance.  The displayed result is literally

`IsCardinalPresentable X κ ↔ ∀ i, IsCardinalPresentable (X i) κ`.

The reverse direction calls `isCardinalPresentable_pi_of_forall hI X`.  That helper uses the `<κ`
bound on `I` to choose a common filtered upper bound for the independently chosen component stages,
and a wide span for the equality half.  It does not assert filtration of `I` itself or a `<κ` bound
on the component diagram indices.

The forward direction is not an evaluator-preserves-colimits shortcut.  It first proves that the
property `P X := ∀ i, IsCardinalPresentable (X i) κ` is a κ-filtered generator.  It then applies
`hP.isPresentable_eq_retractClosure`, obtains a retract `r` of a `Y` satisfying `P`, maps that retract
by `Pi.eval C i`, and uses closure of component presentability under retracts.  This is the requested
retract argument.

### Generator, filteredness, smallness, and colimit APIs

* `Pi.generator Q` is `ObjectProperty.ofObj` applied to
  `x : ∀ i, Subtype (Q i) ↦ (fun i ↦ (x i).val)`.  Hence it is literally the image of the product
  of the representative subtypes, not an arbitrary componentwise predicate.
* `Pi.mem_generator_iff` gives both elimination and introduction:
  membership is `∃ x, (fun i ↦ (x i).val) = X` (with that equality orientation).
* `Pi.smallGenerator` assumes `Small.{w} I` and `ObjectProperty.Small.{w} (Q i)` for every `i`, and
  concludes smallness of the image property.  The accessibility proof supplies these hypotheses;
  it does not claim that an arbitrary product of large generating families is small.
* For the component filtered-generator diagrams `J i`, the construction forms the dependent product
  `∀ i, J i`.  Mathlib's `isCardinalFiltered_pi` has no `<κ` condition on this product index or on
  the individual `J i`; it forms componentwise cocones for every `<κ` test diagram.  This is the
  correct quantifier direction.
* The source separately proves `Small.{w} I`, `Small.{w} (∀ i, J i)`, and local `w`-smallness, then
  supplies `essentiallySmall_of_small_of_locallySmall`.  Thus a large-universe dependent product is
  handled by essential-smallness evidence, not by an unexplained equality cast or by the false claim
  `HasCardinalLT (∀ i, J i) κ`.  Outer-index smallness plus component smallness is what makes the
  product w-small.
* Every diagram object has coordinates from the corresponding `Q i`.  Arbitrary such generator
  images are κ-presentable by the forward helper; there is no extra finite-subfamily or
  bounded-support restriction.
* Public component API consists of `componentCocone`, `coconeOfComponents`, their point/leg simp
  lemmas, `isColimitCoconeOfComponents`, `isColimitComponentCocone`, and
  `hasColimitOfHasColimitCompEval`.  These are sufficient public assembly and component-elimination
  mechanisms; no hidden product-colimit premise is needed by the targets.

### Non-vacuity at `aleph 1`

The example takes `X : ℕ → Type w` and proves a conjunction containing both product accessibility at
`Cardinal.aleph.{w} 1` and the presentability iff.  It derives `HasCardinalLT ℕ (aleph 1)` and then
rewrites component presentability using `Types.isCardinalPresentable_iff`.  Therefore the right-hand
side is `∀ n, HasCardinalLT (X n) (aleph 1)`, as intended.  The countably infinite index makes this
a genuine non-finite instance, and it exercises both final outcomes.

### Required `aleph0` counterexample — present and mathematically correct

The source's `AlephZeroCounterexample` uses the constant `PUnit.{1}` family over `ℕ` in `Type 0`.
Its index is `HasCardinalLT.Set ℕ Cardinal.aleph0.{0}`, hence the finite-subset preorder, which is
`aleph0`-filtered.  At stage `A` and coordinate `n`, the diagram is the subtype of `PUnit` determined
by `n ∈ A`: empty outside the support and singleton inside it.  The legs to the constant singleton
family are evident.

For each fixed `n`, the singleton support `{n}` is a stage.  The component criterion for filtered
colimits in types therefore shows that the constant singleton type is the component colimit;
`Pi.isColimitCoconeOfComponents` assembles these into the full filtered colimit.  This validates the
full-family colimit despite stages having empty coordinates.

Every component `PUnit` is finitely presentable.  If the full family were finitely presentable, its
identity would factor through some finite-support stage `A`.  Choosing `n ∉ A` (`exists_not_mem`)
makes the factoring map at `n` a map from `PUnit` into the empty subtype.  Evaluating it at
`PUnit.unit` yields an element whose property proves `n ∈ A`, a contradiction.  This is exactly the
required empty-coordinate obstruction, not an “outside support” objection to the colimit itself.

**Scope:** this model obstructs deleting the outer-index bound from the componentwise-presentability
iff (and from its forward helper).  It does **not** prove that the unbounded product category is
nonaccessible and does not establish necessity of `hI` for AL 1.1.3(a).

**Explicit Q3 declines:** I do not claim necessity of `hI` for general accessibility, necessity of
full component accessibility for either final conclusion, or necessity of regularity for these
conclusions.  No counterexample for those necessity questions is supplied here.  In particular,
dependence of the construction on these hypotheses is not treated as a necessity proof.

## WFS 2.1.3: accessible small-object factorization

### 1. Named factorization data — pass

`MorphismProperty.llp_rlpFactorizationData` is a `noncomputable def` with exactly the context
`C : Type u`, `[Category.{v} C]`, `(I : MorphismProperty C)`,
`[IsLocallyPresentable.{w} C]`, and `[I.IsSmall.{w}]`, and return type

`FunctorialFactorizationData I.rlp.llp I.rlp`.

There is no added colimit-size, coproduct-stability, accessibility-of-`I`, or uniform-cardinal
parameter in this final declaration.  The name and type concern `I.rlp.llp`, in that order.

The body derives `HasSmallObjectArgument.{w} I` from local presentability, installs regularity of
`I.smallObjectκ`, and returns exactly
`SmallObject.functorialFactorizationData I I.smallObjectκ`.  It is not a substitute factorization or
an approximate middle functor.

Mathlib's `FunctorialFactorizationData` has `Z : Arrow C ⥤ C` and the two natural transformations
`i : Arrow.leftFunc ⟶ Z`, `p : Z ⟶ Arrow.rightFunc`, with factorization and lifting fields.  Thus the
named data has the correct ordinary factorization semantics.

### 2. `llp_rlpFactorizationData_Z_isAccessible` — pass

Its statement is exactly `(llp_rlpFactorizationData I).Z.IsAccessible.{w}` under only the two
intended instances.  In current Mathlib, `Functor.IsAccessible.{w}` means that there exists a
**regular** `κ : Cardinal.{w}` for which the functor is κ-accessible.  κ-accessibility means
preservation of colimits of all w-small κ-filtered shapes; it is not creation of colimits and does
not itself assert their existence.  This final theorem is obtained from the stronger existential
cardinal theorem by `Functor.isAccessible_of_isCardinalAccessible`.

### 3. `exists_llp_rlpFactorizationData_isAccessibleZ` — pass

The existential is over `F : FunctorialFactorizationData I.rlp.llp I.rlp`, followed by
`F.Z.IsAccessible.{w}`.  Its witness is the already named `llp_rlpFactorizationData I`, and its proof
is directly `llp_rlpFactorizationData_Z_isAccessible I`.  Named data and the cardinal-specific
identification precede this short corollary; there is no unnamed duplicate construction.

### Actual `Z`, one-step construction, and all iteration cases

Mathlib defines `SmallObject.functorialFactorizationData`'s object and map fields using the full
`iteration I κ` and its left components.  The cardinal-specific helper explicitly performs
`change (iteration I I.smallObjectκ ⋙ Arrow.leftFunc).IsCardinalAccessible κ'`, with an explanatory
comment, before invoking `isCardinalAccessible_iterationCompLeft`.  Hence the theorem is about the
actual iteration's middle functor, not accessibility of `Arrow C` or of an approximation.

The one-step source and target are coproducts over `FunctorObjIndex`: a generator index together
with the two boundary maps and commutativity proof of a square.  The body constructs
`cellCoproductObjIso` by unpacking representable copowers and reindexing along `squaresEquiv`, and
then `cellCoproductIso : cellCoproduct f X ≅ squareCoproduct f X`.  The orientation is from the
accessibility-friendly sum of representable copowers **to** the actual small-object square
coproduct.  Injection compatibility is supplied before the naturality proof.

`oneStepPushoutCocone` has the actual source-coproduct-to-source map and generating-map coproduct as
its span, and `isColimitOneStepPushoutCocone` checks the pushout after evaluation at every arrow.
This gives accessibility of `functor f ⋙ Arrow.leftFunc`.  To obtain accessibility of the full
`functor f`, the proof separately checks both comma projections: the left uses the preceding result,
while the right is definitionally the original right cocone and is handled by `Arrow.rightFunc`.
The change at this step has an explanatory comment.  It is therefore not a left-projection-only
argument.

Iteration accessibility treats all three cases:

1. at the minimum, transport accessibility from the identity endofunctor by the bottom isomorphism;
2. at successors, use the isomorphism with
   `(iterationFunctor I κ).obj j ⋙ functor I.homFamily`, composing the induction hypothesis with
   accessibility of the **full** one-step endofunctor;
3. at successor limits, apply accessibility of a pointwise colimit of the earlier accessible stage
   functors using well-order continuity.

The full iteration is then handled by its iteration cocone, and only afterwards composed with
`Arrow.leftFunc`.  The successor natural-isomorphism orientations are the correct ones for
transporting accessibility from the known composite to the successor stage.

### Uniform cardinal and sizing

The uniformization lemma applies to a small family `X : ι → C`, with `[Small.{w} ι]`.  It chooses an
accessibility cardinal `κ₀` for `C`, presentability cardinals `κ i` for all family members, a regular
`κ₁` dominating the `κ i`, and a regular `κ₂` suitable for both accessibility and presentability.
The application takes the sum of the families of all left and right endpoints of maps in `I.toSet`;
smallness of this index comes from `I.IsSmall`, not from a new hypothesis.

The resulting `κ'` makes `C` accessible and **both endpoints of every generator** presentable.  It
is independent of `I.smallObjectκ`; no assertion `κ' ≥ I.smallObjectκ` is made or needed.  The
uniform-cardinal premise exists only in the internal iteration section, while the final theorem
obtains `κ'` existentially.

The general pointwise-colimit helper allows an arbitrary diagram category `K`; it separately assumes
`HasColimitsOfShape K E` and w-sized colimits of `E`.  It does not surreptitiously bound `K` by `κ`.
Functor-category colimits are pointwise, and the interchange argument uses preservation at each
vertex.  The explicit `[HasColimitsOfSize.{w,w} C]` assumptions in these internal helper sections are
therefore not additional premises of the three final results.  Mathematically, local presentability
includes cocompleteness at its internally chosen cardinal; the final source does not display a
`HasColimitsOfSize` final premise.

### Empty-to-unit example and deferred computation

`emptyToUnitMorphismProperty` is literally `ofHoms` of the family indexed by `PUnit.{w+1}` whose one
map is `PEmpty.{w+1} → PUnit.{w+1}` in `Type w`.  The local smallness instance unfolds this definition
and uses Mathlib's generic `isSmall_ofHoms`; generic `ofHoms.mk`/`ofHoms_iff` provide introduction
and elimination.  The example instantiates the named factorization data and asserts accessibility
of its actual `Z`, so it is a non-vacuity example.

The example does **not** claim that its optional one-step middle is `X ⊔ Y`.  However, the final file
also contains no sentence explicitly deferring that computation.  If an explicit deferral note is
required, this is a documentation omission; the deferred computation itself is optional and is not
needed by any of the three target statements.

### Q3: necessity models not present as formal examples

The WFS file contains no declarations formalizing the following necessity counterexamples.  These
are audit-level ordinary-mathematical explanations, **not compiled code or additional proved source
claims**:

* **Smallness is sufficient, not necessary for the existential conclusion.**  In a fixed category
  `Type w`, take the proper class `I = ⊤` of all maps, without an `IsSmall.{w}` assumption.  A map
  with RLP against every map is a bijection: RLP against `PEmpty → PUnit` gives surjectivity, and
  RLP against the map from a two-point type to `PUnit` gives injectivity.  Conversely bijections
  are isomorphisms and have RLP against every map.  Every map has LLP against isomorphisms, so the
  pair is `(I.rlp.llp, I.rlp) = (⊤, bijections)`.  Every `f : X → Y` factors as `f ≫ id_Y`, with
  middle object `Y`; functorially the middle functor is `Arrow.rightFunc`, which preserves the
  relevant colimits and hence is accessible.  The class of all maps is not w-small (its identities
  already encode the proper class of all objects of `Type w`).  This addresses necessity of
  smallness for the existence conclusion; it does not create the named small-object definition
  without its premises.
* **Local presentability is sufficient, not necessary for the existential conclusion.**  Take the
  empty category and `I = ⊥`.  There are no arrows, so functorial factorization data and the
  required lifting membership fields are vacuous, with middle endofunctor the empty identity
  functor.  κ-filtered index categories are nonempty, so accessibility of a functor from this empty
  arrow category is vacuous.  The empty category has no initial object and therefore is not locally
  presentable.

No necessity claim for endpoint-presentability, cocompleteness, regularity, or other internal helper
premises follows from these models, and I decline those additional Q3 necessity claims.

## Documentation, placement, and coverage findings

These are explicit corrections/qualifications, distinct from the passing final statement verdicts:

1. Some helper docstrings abbreviate rather than enumerate their conditions.  In particular,
   `isCardinalPresentable_pi_of_forall` mentions component presentability but not the outer `<κ`
   bound or component κ-filtered-colimit assumptions; the signature has both.
   `isCardinalFilteredGenerator_piGenerator` says “small component generators” although its own
   conclusion does not require `Q i` to be small; smallness is separately supplied by
   `Pi.smallGenerator` in the accessibility theorem.  Neither wording changes a final target.
2. The named WFS data and Z-accessibility docstrings rely on their signatures for `[I.IsSmall.{w}]`;
   the existence-corollary docstring does explicitly say “small family” and “locally presentable”.
   No docstring states a stronger theorem without those signature conditions.
3. The optional empty-to-unit one-step computation has no explicit deferral note, as noted above.
4. The two WFS Q3 necessity models are not formalized or explicitly deferred in the source; they
   are supplied only as uncompiled explanations in this report.  The Pi `aleph0` counterexample,
   by contrast, is present as named source definitions and a theorem.
5. Generic colimit-interchange/accessibility API and the general uniform-presentability lemma live
   in `AccessibleFactorization.lean`.  `Functor.isCardinalAccessible_colimit` itself says it is a
   candidate for `Mathlib.CategoryTheory.Presentable.Basic`.  This is a canonical-home review item,
   not a semantic defect in the target declarations.  Helpers have not been counted as final
   targets.
6. The necessary `change`/unfold steps that affect interpretation have explanations: the arrow
   local-smallness specialization, the right-projection step, the actual-`Z` iteration change, and
   the finite-support dependent-family changes.  I found no fragile cast/case repair being used to
   alter a final statement.

## Source checked

The verdicts above refer specifically to the literal declarations in the two named final modules,
not to stale build output.  The principal current Mathlib definitions checked were in
`Presentable/Basic.lean`, `Presentable/LocallyPresentable.lean`,
`Presentable/CardinalFilteredPresentation.lean`, `Presentable/IsCardinalFiltered.lean`,
`Presentable/Type.lean`, `MorphismProperty/Factorization.lean`,
`MorphismProperty/IsSmall.lean`, `MorphismProperty/LiftingProperty.lean`,
`SmallObject/Construction.lean`, `SmallObject/Basic.lean`,
`SmallObject/IsCardinalForSmallObjectArgument.lean`, and the current functor/arrow colimit sources.
No standalone elaboration was treated as a scoped repository verifier.
