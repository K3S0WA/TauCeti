# Independent mathematical audit: `pr/sub-accessible-wfs`

Scope: the retained declarations in the three programme sources named in the task, on base
`6b499472c3d0a85cfd01265ba898e62e04b82f77`. I read the pinned note and roadmap and the
pinned Mathlib definitions. This was read-only. I did not run Lean or Lake and do not claim
compilation. Anonymous examples, `AccessibleWFSChecks`, and the empty-to-unit test block are
outside the retained scope below.

## Actionable corrections

1. **Weaken two local-presentability hypotheses to accessibility.**
   * `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean:140-160`,
     `exists_isCardinalAccessibleCategory_and_isCardinalPresentable`: replace
     `[IsLocallyPresentable.{w} C]` by `[IsAccessibleCategory.{w} C]`. The conclusion and the
     entire uniform-cardinal argument are about accessibility. At line 145 use
     `IsAccessibleCategory.exists_cardinal` instead of `IsLocallyPresentable.exists_cardinal`.
     Pinned Mathlib `Presentable/LocallyPresentable.lean:102-107` already gives
     `IsPresentable` for every object of an accessible category.
   * `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean:178-182`,
     `isomorphismsTopFactorizationData_Z_isAccessible`: make the same replacement. The current
     `infer_instance` still applies: pinned Mathlib `Presentable/Comma.lean:524-533` requires
     only `[IsAccessibleCategory.{w} D]` for `Arrow.leftFunc.IsAccessible`.
   * Do **not** make this change at `Accessible.lean:186-189`,
     `isAccessibleWFS_isomorphisms_top`: local presentability is the first conjunct of its
     conclusion.

2. **Remove a derived instance in iteration accessibility.**
   `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean:382-386`: the explicit
   `[LocallySmall.{w} C]` is implied by `[I.IsCardinalForSmallObjectArgument κ]`. Install
   `SmallObject.locallySmall I κ` in the proofs instead. This projection is pinned Mathlib
   `SmallObject/IsCardinalForSmallObjectArgument.lean:100-101`. This is a Q3 `derived` item,
   not a hypothesis needing a counterexample.

3. **Use filtered colimits, not all colimits, in the two generic accessibility lemmas.**
   In `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean:111-130`, both
   `Functor.isCardinalAccessible_colimit` and `Functor.isCardinalAccessible_of_isColimit` can
   replace `[HasColimitsOfSize.{w, w} E]` by `[HasCardinalFilteredColimits E κ]`. Their only
   extra diagrams are the arbitrary `κ`-filtered `J` in the accessibility goal; the separate
   `[HasColimitsOfShape K E]` remains necessary to form `colimit F`. The existing callers have
   all `w`-small colimits and hence still provide the weaker instance by Mathlib
   `Presentable/Basic.lean:497-498`.

4. **Do not use “regularity is necessary” as a Q3 counterexample.**
   `Fact κ.IsRegular` is *needed to state* the retained cardinal-accessibility and
   presentability propositions. Pinned Mathlib `Presentable/IsCardinalFiltered.lean:42-45`
   takes this instance as a parameter of `IsCardinalFiltered`; `Presentable/Basic.lean:45-55`
   consequently has it for `Functor.IsCardinalAccessible`, and lines 144-149 for
   `IsCardinalPresentable`. `HasCardinalFilteredColimits` and
   `IsCardinalForSmallObjectArgument` also take it explicitly. `OrderBot κ.ord.ToType` is
   likewise part of the exact small-object/iteration formation data.

## Genuine counterexamples

### A. A shared chain model for endpoint presentability

Let `C = ω + 2`, regarded as a poset category, with objects
`0 < 1 < 2 < ... < ω < ω + 1`. It has all small suprema, hence all small colimits. Its
finitely presentable (compact) objects are exactly `0` and the successors: a successor is
compact by the usual filtered-supremum argument, while `ω` is not compact because the filtered
chain of finite `n` has supremum `ω` but no stage admits a map from `ω`. Every object is a
filtered supremum of compact objects below it, so this is a locally finitely presentable
category. All hom-types are small.

For a generator `f : A ⟶ B` and an arrow `π : X ⟶ S` in a poset, a square exists exactly when
`A ≤ X` and `B ≤ S`; it is then unique. With no squares, the empty coproduct is `0` and the
one-step pushout is `X`. With one square, the pushout is the ordinary poset pushout. Mathlib
`SmallObject/Construction.lean:313-315` sends `π` to
`πFunctorObj : functorObj ⟶ S`, so composition with `Arrow.leftFunc` really returns this
`functorObj`.

* **Source hypothesis.** Take `f : ω ⟶ ω + 1`. The target is finitely presentable and the
  source is not. On `π_n : n ⟶ ω + 1`, `n < ω`, there is no square and the one-step middle
  object is `n`. Their filtered colimit in the arrow category is `ω ⟶ ω + 1`, where the
  one-step middle object is `ω + 1`. Thus the middle-object functor does not preserve this
  filtered colimit: its stage colimit is `ω`, not `ω + 1`.
* **Target hypothesis.** Take `f : 0 ⟶ ω`. The source is finitely presentable and the target
  is not. On `π_n : 0 ⟶ n`, there is no square and the one-step middle object is `0`. On the
  filtered colimit `0 ⟶ ω`, the one-step middle object is `ω`.

At the successor step after the displayed colimit, the new arrow is the identity and no further
change occurs; at every finite stage the arrow is already fixed. Consequently these are also
counterexamples for the **full named iteration**, not merely for the present one-step proof.
They apply to the named constructions in
`AccessibleFactorization.lean:337-375`, `:394-442`, `:470-481`, and `:497-503` when the
respective endpoint-presentability assumption is removed. For the direct iteration lemmas,
take the iteration cardinal to be `ℵ₁` (so the generator sources are suitable for the small
object argument) and test accessibility at `ℵ₀`. For the named `llpRlpFactorizationData`, any
chosen positive small-object iteration contains the same first step and then remains fixed on
these arrows.

For `cellCoproduct`/`squareCoproduct` at `:315-333`, choose the copied object to be `1`; the
same diagrams have value `0` at every finite stage and `1` at the colimit, while the stage
colimit is `0`.

For `isCardinalAccessible_shrinkCoyoneda_obj` at `:51-60`, taking `X = ω` in this chain
also directly refutes removal of `[IsCardinalPresentable X κ]` at `κ = ℵ₀`: the represented
hom-functor does not preserve the filtered chain of finite subsets (equivalently, finite
ordinals in this poset) with colimit `ω`.

For `isCardinalPresentable_arrowMk` at `:65-68`, the same two arrows give particularly direct
counterexamples. In a `κ`-accessible category, presentability of an arrow implies
presentability of both endpoints by pinned Mathlib `Presentable/Comma.lean:506-518`. Hence
omitting either endpoint assumption makes the conclusion false for the corresponding arrow
above, while `C` still has all filtered colimits.

These examples do **not** refute `exists_llp_rlpFactorizationData_isCardinalAccessibleZ` or
other existential-`F` statements: a different accessible factorization could exist. Q3 must
mark those removals `declined`, not reuse these examples.

### B. Local presentability in `IsAccessibleWFS`

Take the empty category and the small empty morphism property. It is not locally presentable
(it has no initial object), but the generated lifting pair and the identity-left factorization
are vacuously available. This makes the conclusion of
`MorphismProperty.isAccessibleWFS_of_isSmall` and
`isAccessibleWFS_isomorphisms_top` false when local presentability is removed, because
`IsAccessibleWFS` has `IsLocallyPresentable C` as its first conjunct. The same model separates
`hC` in `IsAccessibleWFS.mk`/`.of` from the other two clauses.

For `hWFS` in those constructors, use `C = Type 0`, `L = R = ⊤`, and the identity-left
factorization. Local presentability and accessible functorial factorization hold, but
`IsWeakFactorizationSystem ⊤ ⊤` fails: on sets `⊤.rlp` is the isomorphisms, not `⊤`.

The empty category is **not** a counterexample to the existential factorization lemmas: there
an accessible functorial factorization exists vacuously. I have no conclusion-failing example
for deleting local presentability from those existential variants, so their Q3 entry is
`declined`.

### C. Preservation and accessibility of the vertices in `AccessibleColimits`

For the `[∀ k, PreservesColimit G (F.obj k)]` hypotheses at
`AccessibleColimits.lean:38-50`, `:64-72`, and `:75-108`, take `D = E = Type 0`, a singleton
`K`, `J = Discrete Bool`, and let `G` be the diagram of two singleton sets. Let the sole
`F.obj k` be the constant-singleton functor. It does not preserve the coproduct `1 ⊔ 1 = 2`:
its value at the colimit is `1`, whereas the colimit of its pointwise values is `2`. The two
objects in the proposed interchange isomorphism are therefore not isomorphic. This is a
conclusion failure, not just failure to elaborate `preservesColimitIso`.

For `[∀ k, (F.obj k).IsCardinalAccessible κ]` at `:111-130`, take `κ = ℵ₀`, `D = E = Type 0`,
a singleton `K`, and the sole vertex `Hom(ℕ, -)`. The colimit over `K` is naturally isomorphic
to that functor. It is not finitely accessible: `ℕ` is the filtered colimit of its finite
subsets, but `id_ℕ` does not factor through any finite subset. Thus the conclusion fails
without the vertex-accessibility assumption.

### D. Small index in uniform presentability

For `exists_isCardinalAccessibleCategory_and_isCardinalPresentable`, take `C = Type w`,
`ι = Type w`, and `X : ι → C` to be the identity family. The index is not `w`-small. There is
no regular `κ : Cardinal.{w}` making every member `κ`-presentable: the member
`κ.ord.ToType` has cardinal `κ`, whereas a `κ`-presentable type has cardinal `< κ` by
Mathlib's `Types.isCardinalPresentable_iff`. The conjunction in the conclusion is therefore
false without `[Small.{w} ι]`.

For `hasColimitsOfShape_discrete_index` at `AccessibleFactorization.lean:96-100`, dropping
`Small.{w} ι` also permits a genuine size failure: in `Type w`, a constant-singleton
coproduct over a non-`w`-small `ι` cannot exist, since its coproduct injections would give an
injection of `ι` into a `w`-small type. Dropping `[HasColimitsOfSize.{w,w} C]` is refuted by
the discrete two-object category and `ι = Bool`: the diagram selecting the two objects has no
coproduct.

### E. Local smallness of arrows

For `arrow_locallySmall` at `AccessibleFactorization.lean:79-82`, dropping
`[LocallySmall.{w} C]` is false in general. For example, in `C = Type (w + 1)`, the
endomorphism type of an object `X = Type w` is not `w`-small. Endomorphisms of `𝟙 X` in
`Arrow C` contain these endomorphisms, so `Arrow C` is not locally `w`-small either, although
`C` has all `w`-small colimits.

## Precise Q3 dispositions and explicit declines

* **Needed to state:** category/functor/morphism data; regularity and order-bottom formation
  data for the cardinal predicates and iteration; local smallness where `shrinkCoyoneda` or
  `squareRepresentable` occurs; the specific colimit instances occurring in the definitions of
  `colimit F`, `cellCoproduct`, `squareCoproduct`, and `SmallObject.functor`; and
  `IsLocallyPresentable C` when it is literally the first conjunct of `IsAccessibleWFS`.
* **Dropped/derived/changed:** the three corrections at the start (two accessibility
  weakenings plus the filtered-colimit weakening), and `LocallySmall C` in
  `IterationAccessibility` derived from `IsCardinalForSmallObjectArgument`.
* **Kept with the counterexamples above:** endpoint presentability for the *named* one-step,
  iteration, arrow-presentability, and named-`Z` statements; vertex preservation/accessibility
  in `AccessibleColimits`; `Small ι` in uniform presentability and the discrete-coproduct
  instance; local smallness in `arrow_locallySmall`; and local presentability in the two
  `IsAccessibleWFS` theorems.
* **`declined` — arbitrary non-small `I`:** no example was found that makes the conclusion of
  `isAccessibleWFS_of_isSmall` or an existential factorization variant fail while all other
  hypotheses hold. The roadmap's `I = ⊤` example on sets is a positive accessible example and
  is not a counterexample. Do not claim that smallness is logically necessary merely because
  the current small-object proof uses it.
* **`declined` — existential variants:** the chain examples concern the named construction,
  not every possible `F`; no counterexample is claimed for deleting endpoint presentability or
  local presentability from `exists_llp_rlpFactorizationData_isCardinalAccessibleZ` and its
  existential siblings.
* **`declined` — `HasCardinalFilteredColimits C κ` in
  `isCardinalPresentable_arrowMk`:** the standard comma proof uses it to obtain endpoint
  colimits from an arrow colimit, but I did not construct a category with a non-pointwise
  filtered arrow colimit. No minimality claim is made.
* **`declined` — full `HasColimitsOfSize C` in `IterationAccessibility`:** the exact iteration
  terms do not require all such colimits, and the current proof uses the stronger assumption
  for `arrow_hasColimitsOfSize`. A sharper statement should use the specific coproduct,
  pushout, iteration-shape, and `κ'`-filtered hypotheses; I did not verify that refactor. This
  must not be recorded as a counterexample-backed necessary hypothesis.
* **`declined` — the factorization/accessibility premises of `IsAccessibleWFS.mk` and `.of`:**
  these are clauses of the roadmap definition, but I did not construct a WFS with no accessible
  factorization. The constructor wrappers themselves may be removed by the separate API audit;
  no mathematical minimality claim is made here.

## Q4 and Q5

* **Q4, source-level only:** the explicit `omit` blocks in `AccessibleFactorization.lean` cover
  the visible structural declarations (`shrinkCoyoneda`, arrow presentability, square map and
  `FunctorObjIndex` helpers). I found no additional obvious section-variable capture besides
  the derived `LocallySmall` instance identified above. This is not a substitute for the
  requested `#check @declaration` binder audit, which I did not run.
* **Q5:** all retained proof bodies are at most 50 lines by direct source-span inspection. The
  longest relevant proofs, including `Functor.colimitPostIso_hom` and
  `isCardinalAccessible_iterationFunctor_obj`, remain well below that limit. Removing the
  examples and test namespaces does not introduce a long proof.

No compilation, lint, axiom check, or exact post-deletion elaboration result is claimed.
