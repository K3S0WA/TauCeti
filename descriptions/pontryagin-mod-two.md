Title: feat: Pontryagin classes mod 2

WAITING: needs `claude/pontryagin-classes`.

Roadmap: CharacteristicClasses

This PR proves that the reductions mod 2 of the Pontryagin classes are the squares of the even Stiefel–Whitney classes. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", which asks for this congruence.

- `TauCeti.of_singularCohomologyRingCoefficientMap_chernClass_complexification`: `cⱼ(ℂ ⊗ E) ≡ wⱼ(E)²` mod 2 for all `j`.
- `TauCeti.of_singularCohomologyRingCoefficientMap_pontryaginClass`: `pᵢ(E) ≡ w₂ᵢ(E)²` mod 2.
- The real bundle underlying `ℂ ⊗ E` is `E ⊕ E`, so its total Stiefel–Whitney class is `w(E)²`, and in characteristic two this is the sum of the squares.

Not here: the Pontryagin square and congruences mod 4.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no characteristic classes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the comparison of Chern with Stiefel–Whitney classes and the Whitney sum formula are the existing ones. No open PR was found with these congruences.
- Q3 Hypotheses: declined — compactness of the base and the fibre inner products come from `TauCeti.chernClass`. The base is Hausdorff because the comparison of `w₂ⱼ` with `cⱼ` assumes it; I have no counterexample without it.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
