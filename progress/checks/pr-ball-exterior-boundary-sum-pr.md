This PR constructs the half-space atlas of a coordinate-ball exterior in a manifold with boundary and proves that its intrinsic boundary is diffeomorphic to the disjoint union of the ambient boundary and the round sphere. Advance `GeometricTopology/README.md`, §1.2, the boundary formula for a ball embedded in the interior of a manifold with nonempty boundary.

The atlas has two direct chart regions: original ambient half-space charts away from the radial sphere, and radial collar charts on that sphere. All four `C^k` transition families are proved. Interior range makes the ambient boundary and radial sphere disjoint and puts every ambient boundary point in the exterior. The resulting intrinsic boundary is exactly their union.

`TauCeti.BallExteriorBoundarySum.diffeomorph` is an actual `C^k` `Diffeomorph` to `(𝓡∂ (n + 1)).boundary X ⊕ Metric.sphere 0 1`, not merely a set equality or homeomorphism. Its inverse fixes each `.inl` ambient-boundary point and sends `.inr u` to `φ (r • u)`. Public forward formulas cover both regions, and separate declarations establish disjointness and non-vacuity. The explicit `Nonempty` ambient-boundary hypothesis is retained. No collar-existence, full-boundary gluing, double, or standalone boundary-sphere diffeomorphism is added.

The exact head `25a9f5b70dec6607beb369f754197301a4a00a32`, based on `0147d8665127319bb41bc35528494e8f81dd9ced`, adds one 947-line canonical boundary module. Full local verifier receipt `25a9f5b70dec-20261222T151752-04xqoho5` is complete and clean: all six stages pass, with 132 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.2.08"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused the existing sphere/cylinder and local-diffeomorphism inverse APIs, ambient chart changes, and boundary-chart characterization. No Mathlib declaration supplies this two-region atlas or its boundary-sum diffeomorphism.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the existing ball-exterior construction assumes a boundaryless ambient manifold, and exact upstream/open-PR/Intention preflight found no claimant for the ambient-boundary sum. The lifted-open-piece alternative was independently checked and repaired to remove a standalone GT1.2.04 result; it is not stacked with this direct construction.
- Q3 Hypotheses: checked — `hφ` supplies radial injectivity and the open atlas, `hφd` supplies all smooth transitions, `hr` defines the positive-radius sphere and side, and `hk : k ≤ ∞` is inherited from the radial local-diffeomorphism theorem. Interior range is necessary for ambient-boundary/radial disjointness; without it an ambient boundary point can meet the deleted sphere. The explicit `Nonempty` ambient-boundary argument preserves the source statement and supplies non-vacuity. Dimension/chart/manifold instances form the exact models.
- Q4 Section variables: checked — full signatures contain exactly the intended normed/inner-product, dimension, Hausdorff, half-space chart and manifold instances, with explicit `hφ`, `hφd`, `hk`, `hr`, interior range and ambient-boundary nonemptiness. Finite-dimensionality and sphere manifold structure are derived locally.
- Q5 Proofs of at most 50 lines: checked — all 72 declarations/abbreviations were independently span-audited. The maximum total declaration span is 47 lines and the maximum measured proof body is 41 lines; every transition, boundary identification and formula remains below the limit.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
