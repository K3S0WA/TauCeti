# GT1.2.03 Direction A — coordinator acceptance

Candidate `607ce430a898ee716866d2f3226c26d6baaf960d` on `pr/ball-exterior-connected`, base
`1bdd5e16ef6a897e8ad9b7de873fcd610f6d9515`, adds 18 lines to
`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean`. Source SHA-256 is
`c159b3f8121e448e35918d7b43a3bcd523a4f2cfc718fd603b46c45104e8822d`.

The new `Topology.IsOpenEmbedding.connectedSpace_ballExterior` returns `ConnectedSpace` on exactly
`↑(ballExterior φ r)`. It uses `frontier_compl` and the open-ball frontier-complement lemma with
the connected embedded sphere for preconnectedness, and an explicit boundary-sphere point for
`toNonempty`. Centre puncture is not substituted.

Independent checks passed: copied warning-fatal replay, **10,962-job** build, ordinary
public-import generic and Euclidean-plane consumers, and official native LocalAxioms checking
(**34 compiled declarations, zero violations**). Its full signature has exactly the intended
normed, proper, Hausdorff and preconnected instances plus `hφ`, positive radius and rank-at-least-two.
The principal axiom report contains only propext/Classical.choice/Quot.sound. Q5 span is 14 lines
and all added lines are at most 93 columns.

This is selected-check acceptance, not full verification or external CI. B remains active; delivery
selection and full verification await its outcome. Coordinator replay is under
`.scratch/coordinator-review-smxydelw5-m1/`.
