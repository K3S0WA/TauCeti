This PR packages the exterior of an embedded open ball as a compact subtype when the ambient space is compact. Advance `GeometricTopology/README.md`, §1.2, the compactness statement for complements of embedded balls.

The new `Topology.IsOpenEmbedding.compactSpace_ballExterior` returns `CompactSpace ↑(ballExterior φ r)` using `isCompact_iff_compactSpace.mp` on the existing set-level `isCompact_ballExterior`. Keeping `hφ` explicit avoids an unsafe global instance and preserves the exact carrier. No closedness or compactness argument is duplicated. Ordinary public-import consumers derive `IsCompact univ` and prove that the zero-radius exterior of the identity on `PUnit` is nonempty and compact.

The exact head `004d5f59e63e05ab3f2fb6de42ec61b3478e47b7`, based on `f37dc3d0950ab157386efe9387f2420642186724`, adds five lines to the canonical ball-exterior module. Full local verifier receipt `004d5f59e63e-20261222T065723-4_d7idll` is complete and clean: all six stages pass, with 34 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.2.02"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused Mathlib's `isCompact_iff_compactSpace`; no specialized ball-exterior subtype declaration exists. This is the required class-level packaging, not a renamed general theorem.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the base contains only the distinct set-level `isCompact_ballExterior`, which remains the sole compactness proof. Exact PR and Intention searches found no competing wrapper. The alternative differs only in its docstring and is not stacked.
- Q3 Hypotheses: checked — the normed additive group supplies the metric ball and `TopologicalSpace X` the ambient/subtype topology. `E=X=ℝ`, `φ=id`, `r=1` shows why ambient compactness is necessary. A constant map from `ℝ` into `Icc 0 1` with `r=1` shows why the open-embedding premise is necessary. No radius, manifold, Hausdorff, collar or gluing hypothesis was added.
- Q4 Section variables: checked — the full signature contains only the intended variables and instances, with implicit `φ`/`r` and explicit `hφ`; no later normed-space, manifold or dimension variables leak in.
- Q5 Proofs of at most 50 lines: checked — the declaration has a one-line proof term and a four-line span. The generic and PUnit consumers also remain only a few lines.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
