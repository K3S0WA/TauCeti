Title: feat: Pontryagin classes

WAITING: needs `claude/complexification-metric`.

Roadmap: CharacteristicClasses

This PR defines the Pontryagin classes `pᵢ(E) = (-1)ⁱ c₂ᵢ(ℂ ⊗ E) ∈ H⁴ⁱ(B; ℤ)` of a real vector bundle over a compact base, from the Chern classes on main, and proves their basic properties. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes".

- `TauCeti.pontryaginClass`, with `TauCeti.pontryaginClass_eq_neg_one_pow_smul_chernClass` for any model space of the projectivization.
- `TauCeti.pontryaginClass_zero`, `TauCeti.pontryaginClass_eq_zero_of_finrank_lt_two_mul`: `p₀ = 1`, and `pᵢ(E) = 0` for `2i > rank E`.
- `TauCeti.singularCohomologyMap_pontryaginClass`, `TauCeti.pontryaginClass_pullback`, `TauCeti.pontryaginClass_eq_of_continuousLinearEquiv`: naturality and invariance under isomorphisms.
- `TauCeti.of_pontryaginClass_hermitianSum`: `pₖ(E₁ ⊕ E₂) = ∑ᵢ pᵢ(E₁) pₖ₋ᵢ(E₂)` plus `(-1)ᵏ` times the sum of the products of odd Chern classes of `ℂ ⊗ E₁` and `ℂ ⊗ E₂`. This is the exact correction term that the roadmap asks for.
- `TauCeti.pontryaginClass_hermitianSum_trivial`: stability.

Not here: that the odd Chern classes of `ℂ ⊗ E` are killed by 2, and with it the Whitney sum formula up to 2-torsion. This follows from `cᵢ(Ē) = (-1)ⁱ cᵢ(E)`, which is in #73883. Also not here: complex bundles, for which #73883 computes `p₁` of the underlying real bundle.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no characteristic classes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no Pontryagin classes were found on main. #73883 (open) computes the first Pontryagin class of the real bundle underlying a complex bundle, `p₁ = c₁² - 2c₂`, through `ℂ ⊗ E ≅ E ⊕ Ē`. The classes here are for all real bundles and all degrees. Outside Tau Ceti, the library `formal-math-library/quantum-topology` defines Pontryagin classes from an abstract system of Chern classes, without theorems about them. For `p₁` it proves existence and uniqueness over a compact base, and invariance under bundle maps over homeomorphisms (`IsFirstPontryaginClass`). The higher classes, the sum formula, stability and vanishing were not found there.
- Q3 Hypotheses: checked — compactness of the base and the fibre inner products come from `TauCeti.chernClass`. The bound `2i > rank E` is sharp, since `p₁` of the oriented plane bundle with Euler class `e` is `e²`, for instance on `ℂP²`.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
