Title: feat: the Euler class of a complexification

Roadmap: CharacteristicClasses

This PR computes the Euler class of the complexification of an oriented real vector bundle, with its sign. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", as preparation for `pᵣ(E) = e(E)²`.

- `TauCeti.map_complexOrientation_complexification`: for an oriented real vector space `W` of dimension `n`, the isomorphism `ℂ ⊗ W ≃ W × W` carries the complex orientation to `(-1) ^ (n choose 2)` times the product orientation.
- `TauCeti.complexEulerClass_complexification_eq_neg_one_pow_smul_singularCup`: `e(ℂ ⊗ E) = (-1) ^ (n choose 2) e(E) ⌣ e(E)` for an oriented bundle `E` of rank `n ≥ 1`, over any base.

Not here: Chern and Pontryagin classes.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no orientation of a complexification and no Euler class.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — `TauCeti.two_smul_complexEulerClass_complexification_eq_zero` on main is the 2-torsion for odd rank and does not contain this formula; the new theorem stands next to it in `Orientation/Complex/Complexification.lean`. Outside Tau Ceti, the library `formal-math-library/quantum-topology` proves the case of a complex line bundle `V` over a compact base in terms of Chern classes, `c₂(ℂ ⊗ V) = -c₁(V)²` (`eq_neg_cup_of_isChernClass_complexified`). General rank and the orientation statement were not found there. #73384 compares the top Chern class with the Euler class and does not concern complexifications.
- Q3 Hypotheses: checked — the sign cannot be left out: `(n choose 2)` is odd for `n = 2`, and `e(E)² ≠ -e(E)²` for the tautological line bundle on `ℂP²`, as an oriented plane bundle. Positive rank is assumed by the definition of the Euler class. The base is arbitrary.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
