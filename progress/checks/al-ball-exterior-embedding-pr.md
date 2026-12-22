This PR proves that the inclusion of a radial ball exterior into its boundaryless ambient manifold is a `C^k` smooth embedding, and exposes the induced relative slice embedding for its half-space source. Advance `GeometricTopology/README.md`, §1.2, the smooth-embedding statement for complements of embedded balls.

A general `TauCeti.IsBicollar.isSmoothEmbedding_subtypeVal_sideChartedSpace` theorem proves both the `C^k` immersion and topological embedding for a side of an existing bicollar. The argument handles collar and interior charts, including at `C^0`, using two new model-change lemmas for postcomposition by a local diffeomorphism. Specializing to the sphere bicollar proves `Topology.IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace`. The induced `IsSliceEmbedding` has slice `Set.range (𝓡∂ (n + 1)) ×ˢ {0}` in the immersion's complement.

The documentation makes the boundary models explicit: the ambient boundary is empty and is not identified with the exterior's intrinsic boundary sphere. The relative slice theorem for a boundaryless ambient manifold is used directly; neither the halfspace-to-halfspace neat theorem nor the boundaryless-source local-flatness theorem is misapplied. A separate ordinary public-import `Examples` module checks the identity chart on Euclidean space, both embedding and slice specializations, and an explicit nonempty exterior. No collar-existence or boundary-gluing theorem is added.

The exact head `9aff98b9791635d10ae18a9ace15a661b5e1bfd1`, based on `0147d8665127319bb41bc35528494e8f81dd9ced`, changes five modules. Full local verifier receipt `9aff98b97916-20261222T115959-4hwmj47j` is complete and clean: all six stages pass, with 136 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.2.07"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused the existing immersion normal forms, local-diffeomorphism API, and `TauCeti.IsSliceEmbedding.of_isSmoothEmbedding`. The two model-change additions handle postcomposition by a local diffeomorphism after shrinking the source chart; no existing declaration supplied that model-range form.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the pre-edit source proved only `ContMDiff` for the exterior inclusion and had no general side-of-bicollar smooth-embedding theorem. Exact upstream/open-PR/Intention preflight found no claimant. The direct specialized alternative is not stacked with this general side-chart implementation.
- Q3 Hypotheses: checked — `hφ` supplies the radial atlas and injectivity, `hφd` supplies the local `C^k` normal form, `hr` defines the positive-radius sphere and side, and the exact manifold/dimension instances form the source and target models. `hk : k ≤ ∞` is inherited from the radial local-diffeomorphism theorem. The general side theorem likewise uses its bicollar, side and local-diffeomorphism hypotheses; no extra boundary-nonemptiness or boundaryless-source assumption was introduced.
- Q4 Section variables: checked — full signatures contain exactly the intended manifold, chart, dimension, open-embedding, local-diffeomorphism, regularity and radius inputs. Finite-dimensionality and sphere manifold structure are derived locally. The relative slice retains the complement of the proof's own immersion, with no hidden additional section hypothesis.
- Q5 Proofs of at most 50 lines: checked — every added declaration, including private helpers, was span-audited. The maximum total declaration span is 47 lines and the maximum measured proof body is 43 lines; all other declarations are shorter.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
