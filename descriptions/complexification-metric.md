Title: feat: the Hermitian metric on the complexification of a vector bundle

Roadmap: CharacteristicClasses

This PR equips the complexification `ℂ ⊗ E` of a real vector bundle with fibre inner products with its Hermitian metric, and identifies the bundles that the theory of Pontryagin classes needs. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, "3.3 Pontryagin classes and integral Bockstein classes". The Chern classes on main are defined for bundles with fibre inner products, so `c(ℂ ⊗ E)` needs this metric.

- `TensorProduct.complexInnerProductSpace`: the Hermitian inner product on `ℂ ⊗[ℝ] W`, compatible with Mathlib's norm on the tensor product, with formulas for real and imaginary parts. Its inner product is main's `LinearMap.BilinForm.sesqComplexification` of the inner product of `W`, so its values on pure tensors are the existing lemma.
- `TauCeti.instContinuousFiberNormComplexification`: the fibre norm of `ℂ ⊗ E` is continuous on the total space.
- `TauCeti.complexificationIsometryHermitianSum`: the real-linear isometries `(ℂ ⊗ E)ₓ ≃ (E ⊕ E)ₓ`, continuous on total spaces.
- `TauCeti.complexificationHermitianSumEquiv`: the complex linear isomorphisms `ℂ ⊗ (E₁ ⊕ E₂) ≃ (ℂ ⊗ E₁) ⊕ (ℂ ⊗ E₂)`, continuous on total spaces.
- `TauCeti.continuous_totalSpaceMk_baseChangeComplex`: the complexification of a continuous family of real linear maps over a map of base spaces is continuous.

Not here: smooth metrics, and characteristic classes.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has the real inner product on `ℂ ⊗[ℝ] W` as an inner product of tensor products over one field, but no Hermitian structure on it.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — `Analysis/InnerProductSpace/Complexification.lean` has a Hermitian structure on `WithLp 2 (Complexification X)`, another type, and `Geometry/Manifold/VectorBundle/Riemannian/Complexification.lean` the same Hermitian form for a smooth metric `g` on a smooth bundle, with its values on pure tensors and the continuity of its fibre norm. That inner product is built from `g`, not from an inner product on the fibres `E x`, and needs a smooth structure; `TauCeti.chernClass` takes fibre inner products on a topological bundle. Changed: both are now visibly the same construction, `LinearMap.BilinForm.sesqComplexification`, instead of a second computation here. #73883 puts a Hermitian metric on `ℂ ⊗ E` for a complex bundle `E`, transported from `E ⊕ Ē`; here `E` is any real bundle.
- Q3 Hypotheses: checked — the base is any topological space and the fibres need not be finite-dimensional. Continuity of the fibre norm of `E` is needed for that of `ℂ ⊗ E`, which contains `E` isometrically. The Hermitian structure is not a global instance: its underlying real inner product equals Mathlib's only propositionally.
- Q4 Section variables: checked — the build and the linters report no unused variable or instance.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
