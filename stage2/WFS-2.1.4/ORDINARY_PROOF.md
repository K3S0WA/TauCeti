# WFS 2.1.4 — ordinary-math plan

Let `C` be locally presentable, `I` small, `κ` regular, and assume both endpoints of every
member of `I` are `κ`-presentable. Let `λ = I.smallObjectκ` be the independently chosen
iteration cardinal of the already-named `llpRlpFactorizationData I`. Write its middle functor as
`Z = iteration I λ ⋙ Arrow.leftFunc`.

1. For each generator `i : A_i → B_i`, `A_i` and `B_i` are `κ`-presentable. Hence the arrow
   `A_i → B_i` is `κ`-presentable in `Arrow C`: a colimit of arrows is computed on sources and
   targets, and a square out of the generator consists of its two legs with a commutativity
   equation. Factorization and eventual equality for the two legs therefore give the same for
   squares. This step needs pointwise filtered colimits, **not** `κ`-accessibility of `C`.
2. Thus each representable `Hom(Arrow.mk i, -)` on arrows preserves `κ`-filtered colimits. After
   shrinking its values to universe `w`, the same holds via `equivShrink`/`uliftFunctor`.
3. A small coproduct of these representables, followed by a constant-object copower, preserves
   `κ`-filtered colimits: filtered colimits commute with small coproducts in `Type`, and constant
   functors preserve them. This is exactly the existing `cellCoproduct` argument.
4. The source and target square coproducts and the original source functor are `κ`-accessible.
   The one-step middle object is their pushout. Filtered colimits commute with this pushout
   pointwise in `C`, so the one-step middle functor is `κ`-accessible. The right projection is
   unchanged, so the whole one-step endofunctor on arrows is also `κ`-accessible.
5. Identity and composition preserve accessibility, and any colimit cocone of `κ`-accessible
   endofunctors has a `κ`-accessible point (the existing pointwise-colimit helper). Transfinite
   induction at successor and limit stages therefore proves that every stage, and then the full
   `λ`-iteration, is `κ`-accessible. Finally compose with `Arrow.leftFunc`, which preserves the
   relevant pointwise colimits.
6. This identifies the middle functor of `llpRlpFactorizationData I` with
   `iteration I λ ⋙ Arrow.leftFunc`, yielding `Z.IsCardinalAccessible κ` without identifying
   `κ` and `λ`. The short existential corollary returns this same named data.
7. At `κ = ℵ₀`, `IsCardinalFiltered J ℵ₀ ↔ IsFiltered J` converts the conclusion to ordinary
   filtered-colimit preservation (or directly uses `Functor.IsFinitelyAccessible`). The endpoint
   hypotheses are used exactly once each.

## Dependency issue to test

The current one-step/iteration lemmas additionally assume `IsCardinalAccessibleCategory C κ`.
That does not follow from local presentability plus the endpoint assumptions. The mathematical
step above suggests this is only an API artifact in the proof that arrows are presentable and
that source/target projections preserve colimits. If it can be removed without altering their
statements' mathematical conclusions, reuse the named iteration argument at the original `λ`.
Otherwise report the mismatch explicitly rather than adding that class as a premise.

## Checks

- Concrete generator: the existing empty-to-singleton family in `Type`; `PEmpty` and `PUnit` are
  finitely presentable, so the `ℵ₀` theorem is inhabited.
- Q3: the prior all-maps-in-`Type` factorization `f = f ≫ id` shows smallness is sufficient, not
  necessary. It says nothing about necessity of local presentability or endpoint presentability.
  Those premise countermodels will be supplied concretely or marked `declined` with exact limits.
- Optional computation `Z_1(f) = X ⊔ Y`, injection followed by surjection, will be attempted only
  after the main theorem; otherwise it remains an explicit deferral.
