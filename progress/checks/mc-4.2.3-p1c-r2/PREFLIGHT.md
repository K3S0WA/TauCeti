# MC §4.2.3 P1c r2 preflight

Run `smy4cckvx`: two Kimi members, maximum reasoning, 400 steps each and 720 minutes.
This is a corrected attempt at the actual pseudo-generating theorem, not a restart of an
unsuccessful run on unchanged assumptions.

## Direction A — clean-base direct induction

- Worktree `verify-cell-filtered-presentation-r2`, branch `pr/cell-filtered-presentation-r2`.
- Exact base `b25e835fdbc46b6a629f9bb8b8de08bf6a09becc`.
- Uses the integrated flattening, selected-cell reindexing and non-strict hom estimate.
- Constructs base-extension subdiagrams and terminal-cell successors with explicit cones.
- Does not repeat the removed `Under.pushout` construction or the strict cutoff route.

## Direction B — checkpoint salvage

- Worktree `verify-cell-filtered-presentation-r2-alt`, branch
  `al/cell-filtered-presentation-r2`.
- Exact base `c984344e8655b6e21157d83306dee50ff4dbec67`.
- Must first address the incompatible `totalAttachment` reindexing paths in the recorded strict
  cutoff test, then construct explicit upper bounds for arbitrary small diagrams.
- `[IsFiltered α]` is only a union hypothesis, not a proof that a bounded filtered family exists.

## Completion gate

Both directions must construct the actual κ-filtered exhaustive short-cell family using
terminal-cell successor stabilization and bounded/cofinal limit induction, prove coverage, and
use it in the solution-set/Smith assembly. The final result must be a combinatorial model
category with the prescribed weak equivalences, `I.rlp.llp` cofibrations and `I.rlp` trivial
fibrations. Another short/strict packaging result is only a checkpoint.

The strict Corollary 8.1.7 estimate remains refuted by the accepted GCH counterexample; only the
integrated non-strict estimate may be used. Earlier obstructions are preserved in
`checks/mc-4.2.3-p1c-checkpoint/`. No accepted result, coordinator replay, full verifier,
external CI, publication or stacked PR is claimed at launch.
