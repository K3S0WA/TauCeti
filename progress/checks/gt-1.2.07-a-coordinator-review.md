# GT1.2.07 Direction A — coordinator acceptance

Candidate `3d0ab34219f22dc31e1290cec4a239f8e7749775` on `pr/ball-exterior-embedding`, base
`0147d8665127319bb41bc35528494e8f81dd9ced`, adds only the 397-line module
`TauCeti/Geometry/Manifold/LocallyFlat/BallExterior.lean`, SHA-256
`37e5c585ce41e9d94cd653860b70e88e4c4fd1aca4118cfd6e57397dfee8c5be`.

`Topology.IsOpenEmbedding.isSmoothEmbedding_subtypeVal_ballExteriorChartedSpace` proves both the
exact `C^k` immersion and topological embedding. The named relative-slice specialization preserves
`Set.range (𝓡∂ (n + 1)) ×ˢ {0}` with the immersion's complement. It does not identify the empty
ambient boundary with the intrinsic boundary sphere or misuse the boundaryless-source local
flatness theorem. Boundary and interior chart arguments handle every `k`, including zero. No
`SmoothCollar`, full-boundary gluing or unmerged GT1.2.04 helper is used.

Independent checks passed: copied warning-fatal replay against the recursively computed
**851-module, 5,106-part** upstream import closure; the **10,980-job** named build; ordinary
public-import generic slice, concrete Euclidean `C^0` smooth-embedding and Euclidean nonempty
consumers; private-aware direct axiom reports for all four principal declarations containing only
propext/Classical.choice/Quot.sound; and official native LocalAxioms (**19 declarations, zero
violations**). The ordinary-import consumer displays the hidden implementation name
`dist_nonneg'✝`; the private-aware principal reports and native checker establish that it is not
an additional axiom in the compiled proof.

Independent Q5 review covered all 14 declarations, including private helpers. The maximum total
declaration span is 38 lines and the maximum measured proof body is 30 lines. Maximum source width
is 99 columns. Diff-check, exact source hash, worktree cleanliness, scope and reuse searches pass.

This is selected-check acceptance, not full verification or external CI. Direction B remains
active; delivery selection awaits its outcome. Coordinator replay, consumers and logs are under
`.scratch/coordinator-review-smxykkhgd-m1/`.
