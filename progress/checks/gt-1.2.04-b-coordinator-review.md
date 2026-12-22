# GT1.2.04 Direction B — coordinator acceptance

Candidate `882681f7977d46758b68f32ebc3c589ca110375d` on `al/ball-exterior-sphere`, base
`0c107738cf41dbb01542771565f7d1bd4499418c`, changes only
`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean` and
`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean` (199 insertions, three deletions). Their
SHA-256 values, unchanged by replay, are respectively
`76c9f1db4a05502d9a1ae56757dc1e5166f4bf7cc9c24a9aa902dd9bc0701cdf` and
`76d9a2522e64180efa53cfe66abfeb9b6746a0923fcb4c1949ba66b10d95dc38`.

Against cached roadmap revision `6fda4a6790f5f0874db363c175ec7112f04067a8`, README 327–334,
`Topology.IsOpenEmbedding.ballExteriorBoundaryDiffeomorph` is an actual `C^k` `Diffeomorph` from
the exact intrinsic manifold boundary to `Metric.sphere 0 1`, not merely a set equality,
homeomorphism or local diffeomorphism. Its inverse is `u ↦ φ (r • u)` and its public forward
formula is `φ (r • (e x : E)) = (x : X)`. Bicollar range and injectivity prove the inverse laws;
the inverse-bicollar projection proves forward smoothness, and the new
`TauCeti.IsBicollar.contMDiff_codRestrict_zero` proves zero-slice smoothness into side charts.
No collar-existence or full-boundary-gluing result was added.

Independent checks passed: copied warning-fatal replay of `BicollarSide` then `BallExterior`
against the 848-module upstream import closure; the **10,970-job** two-module named build;
ordinary public-import generic radial-round-trip and Euclidean non-vacuity consumers; direct
principal axiom reports containing only propext/Classical.choice/Quot.sound; and official native
LocalAxioms checking rooted at `TauCeti` (**121 compiled declarations, zero violations**). The
worktree is clean and the source hashes match the committed blobs.

Independent Q5 spans, including each `:= by` line, are 27, 22, **43**, 3, 6 and 32 lines, all below
50. Diff-check, the 100-column, file-size and diff-size limits pass. No forbidden proof hole,
axiom, option, compatibility alias or out-of-scope file was found. Tau Ceti and pinned Mathlib
searches found no pre-existing side-chart zero-slice smoothness lemma.

This is selected-check acceptance, not full verification or external CI. Direction A remains
active; delivery selection and full verification await its outcome. Coordinator replay, exact
copies, consumers and logs are under `.scratch/coordinator-review-smxyhlmbi-m1/`; background job
`jmxyjfrrm` exited successfully. Disk remained at 74 GiB free (rounded by `df -h`), so no full
verifier was started under the 75-GiB gate.
