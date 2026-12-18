# Submission branches

Updated: 2026-12-18T17:19:46Z

Each listed branch starts from current upstream main and contains only its section's Lean files and necessary
unmerged helpers. Requirements checked here: TauCeti/-only diff, at most 3000 added lines, at most
1250 lines per new file, both cache fetches, complete clean local verification on the exact branch head,
receipt archived locally, then push to the connected fork. No pull request is opened by this programme and
a local receipt is not external CI. Branches already present in this file are ordinary independent PR
branches, not a stacked series; always use the recorded upstream-base hash.

**Immutability.** After a branch is listed here, do not amend, reset, force-push, or add commits to it.
It may change only if the fork branch `claude-notes` explicitly requests that change in `NOTES.md`.
Read `NOTES.md` at every branch/target milestone. On initial inspection and again at the Quillen receipt,
GitHub reported `branch_not_found: claude-notes`; there are therefore no note-requested modifications.
That absence is not permission to imagine an instruction, nor to skip checking it again later.

**Ownership.** TauCetiRoadmap issue #7256 belongs to this programme (K3S0WA). Its targets are not taken by
others. Only targets whose statements need nothing outside upstream main are eligible; pending #61541,
#59133, or any other unmerged helper is not included silently.

## Listed branches

### `pr/quillen-adjunctions`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §2.1.1–§2.1.2.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `54d9c065e3226fc4cc60248571f1b9e342a422e4`.
- **Files:** `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`.
- **Added lines:** 387; no outside-main helper; 0 deletions outside TauCeti/.
- **Receipt:** [pr-quillen-adjunctions-receipt.json](checks/pr-quillen-adjunctions-receipt.json),
  [full log](checks/pr-quillen-adjunctions-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (34s), build (35s), test (39s), lint (188s). 52 declarations, 0 axiom violations;
  73,921 module-system declarations. Receipt id
  `54d9c065e322-20261218T170158-khxyl60i`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/equifiers-inserters`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §1.2.1–§1.2.2 and §5.1.1–§5.1.2.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `852a2192c1c3d7ebbd23db00aa79c9569c9a051e`.
- **Files:**
  - `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  - `TauCeti/CategoryTheory/Presentable/Equifier.lean`;
  - `TauCeti/CategoryTheory/Inserter/Algebra.lean`;
  - `TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean`.
- **Added lines:** 1,584 (165 + 232 + 296 + 891); every new file below 1,250 lines.
- **Receipt:** [pr-equifiers-inserters-receipt.json](checks/pr-equifiers-inserters-receipt.json),
  [full log](checks/pr-equifiers-inserters-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (35s), build (37s), test (39s), lint (171s). 418 declarations, 0 axiom violations;
  73,924 module-system declarations. Receipt id
  `852a2192c1c3-20261218T171209-pluj8k_b`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.
