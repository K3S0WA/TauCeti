Title: feat: integral Stiefel–Whitney classes mod 2

WAITING: needs `claude/integral-stiefel-whitney` and `claude/ring-bockstein-cup`.

Roadmap: CharacteristicClasses

This PR computes the reduction mod 2 of the integral Stiefel–Whitney classes. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes", where this is the reduction formula for `β(wⱼ)`.

- `TauCeti.singularCohomologyRingCoefficientMap_integralStiefelWhitneyClass_add_one`: the reduction of `Wⱼ₊₁(E)` is `w₁(E) ⌣ wⱼ(E) + (j + 1) wⱼ₊₁(E)`. For example, `W₃(E)` reduces to `w₃(E) + w₁(E) ⌣ w₂(E)`.
- The proof does not use Steenrod squares. The reduced Bockstein homomorphism `D` is a derivation with `D x = x²` in degree one. By the splitting principle one may take `w(E) = ∏ (1 + xᵢ)`. With the derivation `N` that multiplies classes of degree `n` by `n`, induction gives `D w(E) = w₁(E) w(E) + N w(E)`.

Not here: the Wu formula for higher Steenrod squares, and the identification of `D` with `Sq¹`.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no characteristic classes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — a search on main and in the open PRs found no such formula. The splitting principle and the product formula for sums of line bundles are the existing ones.
- Q3 Hypotheses: checked — compactness of the base and the fibre inner products come from `TauCeti.stiefelWhitneyClass`. No other hypothesis is made; the formula holds for `j = 0`, where both sides are zero, and above the rank.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
