Title: feat: the Thom space does not depend on the fibre norm

**WAITING** for the branch `claude/thom-map`, whose three commits come first in this one.

Roadmap: GeneralizedCohomology

This PR shows that isomorphic vector bundles have homeomorphic Thom spaces, whether or not the isomorphism preserves the norms. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "5.2 Geometric duality adapter (G5.2)": "Prove independence of embedding, stabilization and metric"; this is the part on the metric for the Thom spaces of 4.2, up to homeomorphism.

- `TauCeti.normPreservingHomeomorph`: an isomorphism `e` of vector bundles of finite rank with continuous fibre norms, rescaled along rays to `v ↦ (‖v‖ / ‖e v‖) • e v`, is a homeomorphism of total spaces that preserves the norm.
- `TauCeti.thomSpaceCongrOfLinearEquiv`: hence the Thom spaces are homeomorphic, over any base.
- `TauCeti.thomSpaceProdHomeomorphHermitianSum`: the maximum norm and the orthogonal sum of inner products on a direct sum give homeomorphic Thom spaces.
- `TauCeti.continuousAt_totalSpace_of_tendsto_norm`: a map into the total space of a vector bundle of finite rank is continuous at a point which it sends to a zero vector, if its projection is, and its fibre norm tends to zero.
- The maximum norm on a direct sum is a continuous fibre norm (an instance).

Not here: isomorphisms over a homeomorphism of the bases, which follow by composing with `TauCeti.thomSpaceCongr`; the homotopy class of the homeomorphism.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked in `Topology` and `Analysis` for Thom spaces, for disc, ball and sphere bundles, and for maps `v ↦ (‖v‖ / ‖e v‖) • e v` ("radial", "norm-preserving", quotients of norms acting on a vector); Mathlib has none of them for bundles.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. The criterion uses the local bound `Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm` on main. Searched on main: `thomSpace`, `Thom space`, `smash`, `radialMap`, `ReducedSuspension`, `OnePoint`; in open PRs: "Thom space", "thomSpace", "Thom/Space.lean", "Thom collapse", "smash product", "one-point compactification bundle". Main's `VectorBundle/Tendsto/Rescale.lean` treats limits of rescaled nonzero vectors, not a map rescaled to preserve the norm. In `formal-math-library/quantum-topology` I found a radial homeomorphism for one model of a Thom space (`library/Canon/Bridge/Proofs/StableHomotopy/ThomModel.lean`), and no comparison of two fibre norms.
- Q3 Hypotheses: declined for `[RCLike 𝕜]` and `[FiniteDimensional 𝕜 F]` — the local bound on main has them; I have no counterexample. Continuity of the fibre norm is needed: over `B = {0} ∪ {1/n}` and the trivial line bundle, the norm which is `|·|` over `0` and `n |·|` over `1/n` is not continuous at `0`, and `(1/n, 1/n)`, of norm `1`, tends to the zero vector, so the Thom space is not Hausdorff, while that of the constant norm is.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 25 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
