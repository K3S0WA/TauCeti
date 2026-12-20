# Coordinator review — bounded smooth-ball exterior, Direction A

## Verdict

Accepted locally on 2026-12-20 as the complete GT1.2.01 construction from `smxw9il3b/m1`.
This is an accepted local Ultramath verdict and complete local scoped receipt, not a public
branch, PR, external CI result, external review or merge. `finish` was **not** selected: Direction
B continues its independent construction/semantic check.

## Exact candidate and canonical statement

- Assigned worktree/branch: `../verify-gt-bounded-bicollar`, `gt/bounded-ball-bicollar`.
- Base: upstream `c56d11703a4ecee25d7a6158511799381da786a6`.
- Local candidate commit: `ac9ec349327a44d6553a5fe059b59b4a19ed129b`.
- Only `TauCeti/Geometry/Manifold/Boundary/BoundedBallExterior.lean`, 758 physical lines;
  758 insertions and no deletions. Worktree `git status --porcelain` is empty.
- Source SHA-256, identical in member file, worktree and committed blob:
  `8c8c4cd45d16f3a6952a18b07dc3cbf4937a41ea9d7a6adc68c70d6a8e900e3b`.
- Lean `4.38.0-rc1`; Mathlib `59eeb892afd065d2c2235b764388c2ea2f47e00b`.

The canonical paragraph at GeometricTopology README 326–340 was reread on roadmap
`7aa8c96fd2d4e625cdb91f1330aeb7e5a8cebf71`. It asks for the complement `M ∖ e(B°)` of the
embedded closed unit ball, with boundary `e(Sⁿ⁻¹)`, interior charts of `M`, and radial
coordinates `1 ≤ r < 1 + δ`. The submitted declaration literally carries the complement subtype
rather than substituting an unrelated generic exterior. It uses
`e ∘ univBallToOpenBall 0 hR ∘ sphereBicollar id`, where the middle map is explicitly onto `e`'s
existing bounded source; it does not invent an ambient extension.

The source and proof establish the bounded surjectivity/norm/image formulas, exact unit-sphere
zero slice, nonnegative-time exterior preimage, closed-ball compactness and actual annulus with
bounded-source membership supplying `r < R`. `IsBicollar.sideChartedSpace` supplies the atlas,
including its existing overlap and ambient-interior-chart arguments. Boundary, interior and
smooth subtype inclusion are separate declarations. The literal `n ≥ 1` wrappers use scoped
`NeZero.of_pos hn`; the ordinary-import consumer instantiates `n = 1` and checks the two-point
boundary and nonempty Euclidean exterior. No `sorry`, `admit`, extra axiom, `native_decide`,
custom `set_option`, anonymous example or weakened carrier was found.

## Coordinator replay

Command chain used the pinned wrapper with `--repo ../verify-gt-bounded-bicollar`, not system Lean.
A before/after hash guard compared the exact member and worktree sources. The command

```sh
python3 .skill/tauceti-contribute/scripts/tauceti.py \
  --repo ../verify-gt-bounded-bicollar \
  lake env lean -DwarningAsError=true \
  .ultramath/smxw9il3b/m1/BoundedBallExterior.lean
```

was launched as background job `jmxwbcux2` after `df -h` showed 36 GiB free, permitted for this
small replay. It exited **0** in about ten seconds; before/after source hashes are identical. Its
log is `bounded-ball-r1-coordinator-replay.log`. A separate ordinary-import consumer replay also
exited **0** and retained consumer SHA-256
`0b9563b4bca499665f4dd564ccf4350c91650f34c3c1194d7b7a9592f05aa6b3`; see
`bounded-ball-r1-coordinator-consumer.log` and `bounded-ball-r1-consumer.lean`.

## Exact receipt and limitations

The member's clean full verifier log and `full-verify-receipt.json` were inspected directly;
coordinator copies are `bounded-ball-r1-verify.log` and `bounded-ball-r1-receipt.json`.
Receipt id `ac9ec349327a-20261220T203923-h9yfaf2w` reports the exact head/base above, one changed
file, `dirty=false`, `ok=true`, `complete=true`, and all six local stages passing:

- precheck;
- cache-mathlib;
- cache-tauceti;
- build;
- test: 93 compiled declarations, **zero private-artifact axiom violations**, and module-system
  scope of 77,852 Tau Ceti modules;
- lint and local sources.

The scoped test reports the permitted private-artifact check, not an upstream full transitive
audit or CI verdict. All `.olean` parts remain in the candidate worktree; their declaration-family
checks were not replaced by the earlier opaque-output misreading. No content is added to
`SUBMISSIONS.md` from this local acceptance. The local candidate branch and worktree are preserved.
