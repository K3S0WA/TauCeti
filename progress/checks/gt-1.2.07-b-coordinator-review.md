# GT1.2.07 Direction B — coordinator acceptance and delivery selection

Candidate `9aff98b9791635d10ae18a9ace15a661b5e1bfd1` on `al/ball-exterior-embedding`, base
`0147d8665127319bb41bc35528494e8f81dd9ced`, changes five `TauCeti/` modules (398 insertions,
three deletions). Its exact source hashes are recorded in
`.scratch/coordinator-review-smxykkhgd-m2/logs/source-hashes-after-replay.log`.

The general `TauCeti.IsBicollar.isSmoothEmbedding_subtypeVal_sideChartedSpace` proves both `C^k`
immersion and topological embedding for a side of an existing bicollar. Its sphere-bicollar
specialization is the exact requested ball-exterior smooth embedding, and the separate module
exposes the correct relative `IsSliceEmbedding`. The documentation explicitly rejects the false
ambient-boundary equality. No collar-existence, full-boundary gluing or unmerged GT1.2.04 helper
is used. Two model-change lemmas are placed at their canonical general API level, and the
Euclidean checks live in a separate ordinary public-import `Examples` module.

Independent checks passed: all five copied sources replayed warning-fatal in dependency order
against the recursively computed **848-module, 5,088-part** upstream closure; the **10,982-job**
named build including the consumer; direct principal/consumer axiom reports containing only
propext/Classical.choice/Quot.sound; and native LocalAxioms (**136 declarations, zero
violations**). A scoped lint-only verifier also passed in 350 seconds with `ok=true`,
`complete=false`, `dirty=false`; this is not a complete verifier receipt. The initial Examples
replay failure was only a missing scratch output directory, corrected before its successful run.

Independent Q5 review covered every added declaration, including private helpers. The maximum
declaration span is 47 lines and maximum measured proof body 43 lines. Diff-check, all five source
hashes, worktree cleanliness, 100-column/file/diff limits, scope and reuse searches pass.

B is selected for delivery over A because the general side-of-bicollar theorem is at the canonical
abstraction level, the model-change API is reusable, and the diff size is effectively the same as
A's single-file specialized proof. A remains an accepted smaller-footprint local alternative and
is not stacked. This selection is not full verification or external CI; the complete verifier and
delivery package remain pending.
