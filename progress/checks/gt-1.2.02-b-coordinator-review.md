# GT1.2.02 Direction B — coordinator acceptance

Candidate `0b8f3c07ee52d82ac4d7cf49bebc57f40eb3dad7` on `al/ball-exterior-compact`, base
`f37dc3d0950ab157386efe9387f2420642186724`, adds five lines to
`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean`. Source SHA-256 is
`8db228dd0816f151cba38c4cfc77674b5358e4a148d77a17c15881803fd144d4`.

The new four-line theorem `Topology.IsOpenEmbedding.compactSpace_ballExterior` returns
`CompactSpace ↑(ballExterior φ r)` using only `isCompact_iff_compactSpace.mp` on the existing
set-level theorem. Keeping `hφ` explicit avoids an unsafe global synthesis obligation. No duplicate
set-level `IsCompact` result, collar/gluing declaration or additional hypothesis was added.

Independent checks passed: copied warning-fatal replay, **10,962-job** named build, ordinary
public-import generic and PUnit consumers, and official native LocalAxioms checking (**34 compiled
declarations, zero violations**). Wrapper and both consumer axiom reports contain only
propext/Classical.choice/Quot.sound. Its full signature has exactly the intended
`NormedAddCommGroup`, `TopologicalSpace`, `CompactSpace`, `φ`, `r`, and explicit `IsOpenEmbedding φ`
inputs. Q5 and line limits pass.

This is selected-check acceptance, not full verification or external CI. A remains active; delivery
selection and full verification await its outcome. Coordinator replay is under
`.scratch/coordinator-review-smxyb9r3p-m2/`.
