Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4,
TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md lines 354–367.

### 6.1 The limit theorem

**6.1.1.** Prove: for accessible categories and accessible functors, the inserter, the equifier, the
pseudopullback and the categories of (co)algebras of Layer 5 for accessible (co)pointed endofunctors and
(co)monads are accessible, and their projections and forgetful functors are accessible. (Pos,
Cor. 9.2, p. 28; Makkai–Paré, Thm 5.1.6.)

*Proof route.* Choose a regular `λ` for which all the categories and functors involved are
λ-accessible; by §1.1.2 they have and preserve colimits of λ-indexed chains. Mathlib's uniformization,
applied to the finite family of functors, gives `κ` sharply above `λ` for which the categories are
κ-accessible and the source functors preserve κ-presentable objects, so `(κ, λ)` holds.

*Needs:* §1.1.2, §1.2.4, §2.1.4, §3.1.1, §5.2.1, §5.2.2; Mathlib
`IsCardinalAccessibleCategory.uniformization_of_small`, `Cardinal.SharplyLT`.
