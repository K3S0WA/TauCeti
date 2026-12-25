Live unauthenticated GitHub issue-search API checks, 2026-12-25T02:47:31Z–02:47:57Z.

- `compactSpace_ballExterior` returned zero with `incomplete_results=false` (`open-pr-compact.json`).
- `connectedSpace_ballExterior` returned zero with `incomplete_results=false` (`open-pr-connected.json`).
- `ballExteriorBoundaryDiffeomorph` returned zero with `incomplete_results=false`
  (`open-pr-sphere.json`).
- `boundedBallExteriorChartedSpace` returned zero with `incomplete_results=false`
  (`open-pr-bounded.json`).

Scope reconstruction: the parents of the accepted GT1.2.02–04 commits are byte-identical to current
upstream for both existing files. The branch cherry-picks ac9ec349327, 004d5f59e63, 607ce430a89 and
882681f7977 onto main, producing 182/+3, 40/+0 and 758/+0 numstat lines. GT1.2.05–07 are not included.
