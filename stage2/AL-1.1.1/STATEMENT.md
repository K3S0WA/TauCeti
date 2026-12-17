# AccessibleLimits §1.1.1: exact statement audit

Primary source: Leonid Positselski, *Notes on limits of accessible categories*, arXiv:2310.16773,
Proposition 1.2, p. 6 (downloaded as `sources/positselski-2310.16773.pdf`; extracted text lines
233–259). The checkout's `TauCeti/CategoryTheory/ObjectProperty/CardinalInd.lean` already proves
this target; this run does not reproduce it.

## Final Lean statement written before proof assembly

```lean
theorem directedColimits_presentables
    {K : Type u} [Category.{v} K] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (S : ObjectProperty K)
    (hS : S ≤ isCardinalPresentable K κ) :
    (S.cardinalInd κ).IsClosedUnderCardinalFilteredColimits κ ∧
      IsCardinalAccessibleCategory (S.cardinalInd κ).FullSubcategory κ ∧
      (∀ X : (S.cardinalInd κ).FullSubcategory,
        IsCardinalPresentable X κ ↔ S.retractClosure X.obj) ∧
      (∀ E : K, S.cardinalInd κ E ↔
        ∀ {T : K} (f : T ⟶ E) [IsCardinalPresentable T κ],
          ∃ (Y : K) (g : T ⟶ Y) (h : Y ⟶ E), g ≫ h = f ∧ S Y)
```

## Hypothesis-by-hypothesis comparison

* `K : Type u` and `Category.{v} K` are the ordinary category data, exactly Positselski's `K`.
* `κ : Cardinal.{w}` and `[Fact κ.IsRegular]` are Mathlib's standing regularity convention for
  `IsCardinalAccessibleCategory`, presentability, and `IsCardinalFiltered`; no new mathematical
  assumption is introduced. Positselski's section convention already takes `κ` regular.
* `[IsCardinalAccessibleCategory K κ]` is exactly `K` κ-accessible, not locally κ-presentable.
* `S : ObjectProperty K` is a full subcategory, matching `S ⊂ K_<κ` in the source.
* `hS : S ≤ isCardinalPresentable K κ` states membership in `K_<κ` pointwise, not merely that
  objects of `S` are presentable in the generated subcategory.
* There is deliberately no separate `[ObjectProperty.Small S]` or `[EssentiallySmall S]` binder.
  In an accessible category the whole property of κ-presentable objects is essentially small;
  hence `ObjectProperty.EssentiallySmall.of_le hS` derives the required smallness. This is the
  categorical, isomorphism-invariant reading of the source's set bound; no family of large
  diagrams is admitted. `S.cardinalInd κ` itself quantifies only over `J : Type w` with
  `SmallCategory J` and `IsCardinalFiltered J κ`.

## Clause-by-clause comparison

1. The first conjunct is precisely closure under κ-filtered colimits computed in `K`, via
   `ObjectProperty.IsClosedUnderCardinalFilteredColimits`; it is not merely existence of colimits
   in the subcategory.
2. The second conjunct says `(S.cardinalInd κ).FullSubcategory` is κ-accessible at the same `κ`.
3. The third quantifies over objects of that full subcategory, measures presentability there, and
   uses `S.retractClosure X.obj`, i.e. retracts in `K`. Both directions are present.
4. The fourth has both directions of membership in `S.cardinalInd κ`. `T` ranges over all
   κ-presentable objects of `K`, the factorization equation is in `K`, and `Y` is an object of `S`.
   Nothing requires maps out of objects of `S`, nor maps between arbitrary objects.

## Named API and downstream witness

The existing named definitions/results used are `ObjectProperty.cardinalInd`,
`cardinalInd_iff_exists`, `isClosedUnderCardinalFilteredColimits_cardinalInd`,
`isCardinalAccessibleCategory_cardinalInd`, and
`isCardinalPresentable_cardinalInd_iff_retractClosure`. The standalone file compiles the existing
introduction API on the complete `ℵ₀`-presentable generator of `Type 0`: the natural numbers belong
to the resulting cardinal ind-completion. This is a concrete downstream witness, not an
empty-property example.
