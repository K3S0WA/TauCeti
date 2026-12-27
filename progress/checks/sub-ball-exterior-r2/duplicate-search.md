# Duplicate search — second-note TauCeti#70405 repair

Pinned-Mathlib and upstream-main source searches found no declaration named
`univBallToOpenBall`, `unitBallParameter`, `norm_coe_univBallToOpenBall`,
`univBallToOpenBall_image_sphere`, `isLocalDiffeomorph_univBallToOpenBall`, or
`boundedRadialBicollar_apply` outside the original bounded-exterior source being repaired.
The implementation reuses `OpenPartialHomeomorph.univBall`, its calculus and open-embedding API,
`SmoothEmbedding.ofOpens`, `Set.inclusion`, and the existing bicollar-side atlas rather than
copying them. The accepted #70406 worktree contains none of the moved open-ball names.

Live unauthenticated GitHub issue-search API checks, 2026-12-27T04:59:44Z–04:59:45Z:

- `repo:TauCetiProject/TauCeti is:pr is:open univBallToOpenBall`: one result, the repaired PR
  TauCeti#70405 itself; `incomplete_results=false`.
- The same search for `unitBallParameter`: zero results; `incomplete_results=false`.
- The same search for `boundedRadialBicollar_apply`: one result, TauCeti#70405 itself;
  `incomplete_results=false`.

No independent open-PR duplicate was found. GitHub issue search indexes PR text, not every diff;
the local source and alternative-worktree comparisons supply the defining-formula check.
