# Disk-full recovery — GT1.2.03 verifier

The connectedness verifier stalled at `2026-12-22T08:05:05Z`; its log ends with
`No space left on device (os error 28)` and no valid receipt. Free space reached **24 MiB**. The
verifier was stopped, and work resumed at `2026-12-22T09:02:16Z` after cleanup and a rerun with a
one-minute disk watchdog.

Preserved: all source files, branches, local and unpushed commits, worktrees, receipts, canonical
shared Mathlib/Tau Ceti package caches, and target artifact families. The successful target
artifacts are under `.scratch/gt-1.2.03-a-rerun-full-artifacts/`.

Removed only rebuildable outputs:

- the connectedness full-build tree (59 GiB restored);
- connected/compact/Morse/Cat target worktree build trees (14 GiB restored);
- older projective/properness/homotopy build trees and the abandoned `smxxk6py4/m1/merged` replay;
- replay-only import-closure copies, after archiving small target artifact families under
  `.scratch/recent-target-artifact-archive/`;
- 1.89 GiB of interrupted Git temporary packs, followed by `git gc --prune=never` (all refs kept);
- one abandoned bounded-ball duplicate dependency store (8.5 GiB), not the canonical shared package
  cache used by current worktrees.

Free-space milestones were 24 MiB → 55 GiB → 69 GiB → 70 GiB → 78 GiB. PR 63040's scoped test then
consumed cache space, followed by a rerun at 79 GiB. After its successful receipt was saved, the new
full-build tree was deleted immediately, restoring 79 GiB again. The new RULES.md gate requires 75
GiB before every full verifier, only one full-build tree at a time, immediate post-receipt cleanup,
and a one-minute watchdog that stops a build below 10 GiB.
