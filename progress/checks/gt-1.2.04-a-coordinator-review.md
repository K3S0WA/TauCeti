# GT1.2.04 Direction A — coordinator acceptance

Candidate `686b7c13e204cc6be9323cf3a3649724350cc25e` on `pr/ball-exterior-sphere`, base
`0c107738cf41dbb01542771565f7d1bd4499418c`, changes the same two canonical modules as B (252
insertions, one deletion). Source SHA-256 values are
`ac4f5ec1b1c69acca06118e6337db9cac7c1f731132db7f5fbf74d6d54acf454` for `BallExterior.lean`
and `eb6d76cbd7c70834653686c56078e966f2ea5075f9545bc6bb559ab615afb3cc` for
`BicollarSide.lean`.

`Topology.IsOpenEmbedding.boundaryBallExteriorDiffeomorphSphere` is an actual `C^k` `Diffeomorph`
on the exact intrinsic boundary to `Metric.sphere 0 1`. Normalized `invFunOn` is the forward map;
`u ↦ φ (r • u)` is the inverse. Injectivity and the boundary-set identification prove both inverse
laws, smooth inverse-on-range proves forward smoothness, and the new
`TauCeti.IsBicollar.contMDiff_boundaryMk` proves radial-inverse smoothness into the actual
boundary. Public forward, inverse and radial application formulas are present.

Independent checks passed: copied warning-fatal replay, the **10,970-job** named build, generic
and Euclidean-plane public-import consumers, full-signature inspection, direct private-aware
axiom reports for all 13 principal declarations and both generic consumers, and native
LocalAxioms (**129 compiled declarations, zero violations**). The independent Q5 maximum is 44
lines (`contMDiff_boundaryMk`); every other new proof is at most 24 lines. Diff-check, scope,
100-column/file/diff limits and source hashes pass. The member's scoped lint receipt is `ok=true`,
`complete=false`, `dirty=false`.

The first coordinator replay stopped on the known `-R` single-artifact-root harness issue. A
complete closure was then hard-linked at the identical base and both changed target artifact
families were removed before recompilation; no candidate artifacts were mixed and no source was
changed. This was not a proof failure.

This is selected-check acceptance, not full verification or external CI. A remains an accepted
local alternative; B was selected for the single delivery package. Coordinator replay and logs are
under `.scratch/coordinator-review-smxyhlmbi-m2/`.
