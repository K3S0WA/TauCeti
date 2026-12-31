Title: feat: integral Stiefel–Whitney classes

WAITING: needs `claude/ring-bockstein`.

Roadmap: CharacteristicClasses

This PR defines the integral Stiefel–Whitney classes `Wₖ(E) = β(wₖ₋₁(E)) ∈ Hᵏ(B; ℤ)` of a real vector bundle over a compact base and proves their basic properties. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", which asks for the definition, naturality, 2-torsion, `W₁ = 0` and `Wₖ(E) = 0` for `k > rank E + 1`.

- `TauCeti.integralStiefelWhitneyClass`: the classes, with `W₀(E) = 0`.
- `TauCeti.integralStiefelWhitneyClass_add_one_eq_zero_iff`: `Wₖ₊₁(E) = 0` exactly when `wₖ(E)` is the reduction of an integral class.
- `TauCeti.two_smul_integralStiefelWhitneyClass`, `TauCeti.integralStiefelWhitneyClass_one`, `TauCeti.integralStiefelWhitneyClass_eq_zero_of_finrank_add_one_lt`: `2 Wₖ = 0`, `W₁ = 0`, and vanishing above the rank plus one.
- `TauCeti.singularCohomologyMap_integralStiefelWhitneyClass`, `TauCeti.integralStiefelWhitneyClass_pullback`, `TauCeti.integralStiefelWhitneyClass_eq_of_continuousLinearEquiv`: naturality and invariance under isomorphisms.
- `TauCeti.integralStiefelWhitneyClass_hermitianSum_trivial`: stability. For this, `TauCeti.stiefelWhitneyClass_hermitianSum_trivial` and its form for total classes are added to `StiefelWhitney/Total.lean`.
- `TauCeti.integralStiefelWhitneyClass_eq_zero_of_complex`: all `Wₖ` vanish for the real bundle underlying a complex vector bundle; in particular `W₃ = 0`, because `w₂` is the reduction of `c₁`.

Not here: the reduction of `Wₖ` mod 2, `c₁(ℂ ⊗ E) = β(w₁(E))`, and `Spinᶜ` structures.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no characteristic classes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — a search on main and in the open PRs found no integral Stiefel–Whitney classes.
- Q3 Hypotheses: checked — compactness of the base and the fibre inner products come from `TauCeti.stiefelWhitneyClass`. The bound `k > rank E + 1` is sharp: for the tautological line bundle `γ` on `ℝP²` the class `W₂(γ)` is the non-zero element of `H²(ℝP²; ℤ) = ℤ/2`. The base is Hausdorff only in the vanishing for complex bundles, where the comparison of `w₂ᵢ` with `cᵢ` assumes it; I have no counterexample without it.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 25 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
