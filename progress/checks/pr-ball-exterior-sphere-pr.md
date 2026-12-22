This PR constructs the radial `C^k` diffeomorphism from the intrinsic boundary of a ball exterior to the round unit sphere. Advance `GeometricTopology/README.md`, §1.2, the boundary-sphere diffeomorphism for complements of embedded balls.

The inverse is exactly `u ↦ φ (r • u)`. The forward map reads the first component of the inverse sphere bicollar; boundary-range identification and bicollar injectivity prove both inverse laws. Smoothness of the forward map follows from local-diffeomorphism inverse-on-range smoothness. A new general `TauCeti.IsBicollar.contMDiff_codRestrict_zero` lemma proves that a bicollar's zero slice is smooth into its side charts, supplying inverse smoothness. Public computation lemmas give the radial inverse and the forward identity `φ (r • (e x : E)) = (x : X)`. This is an actual `Diffeomorph`, not only a set equality, homeomorphism, or local diffeomorphism. Ordinary public-import consumers check a radial round trip and Euclidean non-vacuity in every dimension.

The exact head `882681f7977d46758b68f32ebc3c589ca110375d`, based on `0c107738cf41dbb01542771565f7d1bd4499418c`, changes two canonical boundary modules. Full local verifier receipt `882681f7977d-20261222T102021-1zluhd6v` is complete and clean: all six stages pass, with 121 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.2.04"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused `IsLocalDiffeomorphOn.contMDiffOn_invFunOn`, manifold-boundary inclusion smoothness, and the sphere/cylinder API. No existing Mathlib declaration packages this ball-exterior boundary as a `Diffeomorph`; the only new general lemma concerns Tau Ceti's own side charts.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — pre-edit source supplied the boundary-set identification and radial smooth data but no boundary-sphere `Diffeomorph` or side-chart zero-slice smoothness lemma. Exact upstream/open-PR/Intention preflight found no claimant. An independent normalized-preimage proof was also checked but is not stacked with this smaller inverse-first implementation.
- Q3 Hypotheses: checked — `hφ` supplies the charts and radial injectivity (a constant map collapses the sphere), `hr` is needed for the radial identification and side description, and `hφd` is needed for forward smoothness. The manifold and dimension instances form the exact source and target models. `hk : k ≤ ∞` is inherited from the existing radial local-diffeomorphism theorem; no analytic `ω` strengthening is claimed. No additional hypothesis appears in the principal declaration.
- Q4 Section variables: checked — full signatures contain exactly the intended normed/inner-product, dimension, Hausdorff, charted-space and manifold instances, with explicit `hφ`, `hφd`, `hk`, and `hr`. Finite-dimensionality and sphere nonemptiness are derived locally, not added as assumptions.
- Q5 Proofs of at most 50 lines: checked — independent declaration-span audit gives 27, 22, 43, 3, 6, and 32 lines for the six new principal declarations, including each `:= by` line. The maximum is 43; inverse computation, forward smoothness, zero-slice smoothness, and the final packaging are separate lemmas.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
