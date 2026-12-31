Title: feat: the top Pontryagin class is the square of the Euler class

WAITING: needs `claude/pontryagin-classes` and `claude/complexification-euler-class`.

Roadmap: CharacteristicClasses

This PR proves `pᵣ(E) = e(E)²` for an oriented real vector bundle of rank `2r > 0` over a compact base. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", which asks for this formula.

- `TauCeti.pontryaginClass_eq_singularCup_eulerClass`: the formula, in integral cohomology.
- The top Chern class of `ℂ ⊗ E` is the Euler class of its complex orientation, which is `(-1) ^ (2r choose 2) e(E)²`. This sign is `(-1)ʳ`, the sign in the definition of `pᵣ`.

Not here: rank `0`, where the Euler class is not defined on main.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no characteristic classes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the proof uses `TauCeti.chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass` from main. No open PR was found with this formula. Outside Tau Ceti, the library `formal-math-library/quantum-topology` has the case `r = 1` for the plane bundle underlying a complex line bundle over a compact base, as `c₂(ℂ ⊗ V) = -c₁(V)²` (`eq_neg_cup_of_isChernClass_complexified`).
- Q3 Hypotheses: checked — compactness of the base and the fibre inner products come from `TauCeti.pontryaginClass`. The rank is written as `m + 1 = 2r` because the Euler class on main is defined for positive rank.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — the only proof is under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
