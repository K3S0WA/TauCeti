# TauCeti#70405 round-5 repair report

## Outcome

Repaired all four review findings and completed the whole-branch review at a clean committed
TauCeti-only HEAD:

- Branch: `pr/sub-ball-exterior-r5`
- Candidate: `94ef67eda34c23721c97b46e1e01e23f9c8a1119`
- Exact base: `3b8e3a1a5e2eba91c26ce3194549ead045dc29af`
- Lean: `v4.38.0-rc2`
- Mathlib: `3b556f815b813d7d43e156c4ffc2c07abb413ce0`
- Worktree status: clean (`## pr/sub-ball-exterior-r5`)
- Dependency pins, lakefile, scripts, `.github/`, coordinator records and other worktrees unchanged.
- No push, PR, issue, comment, external CI claim, publication, full-library build or full verifier.

The radius-`r` map is now the bundled `ballDiffeomorph` built from `unitBallDiffeomorph` and
`Diffeomorph.smulAdd`; the general `IsBicollar.sideBoundaryDiffeomorph` proves both exterior
boundary statements. Public membership/parameter APIs and the three documentation findings are
repaired, closed-ball lemmas hold for arbitrary `n`, and the old hand-built radial/local-
diffeomorphism layer is deleted. Q3 also removed an unnecessary nonemptiness radius hypothesis
and weakened bounded radial smoothness from `1 < R` to `0 < R`.

## Complete target diff

`target.diff` is the full diff from the exact base to the candidate. Its SHA-256 is
`6fdcc3af9b25f54f3f7a81d0b72a895241460dad81e8c247912f7d7798afdcf7`.
`target-files.txt` and `target-stat.txt` contain the file inventory and statistics:

```text
M  TauCeti/Analysis/Normed/Module/Ball/Homeomorph.lean
M  TauCeti/Geometry/Manifold/Boundary/BallExterior.lean
M  TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean
A  TauCeti/Geometry/Manifold/Boundary/BoundedBallExterior.lean
M  TauCeti/Geometry/Manifold/Instances/OpenBall/Diffeomorph.lean
M  TauCeti/Geometry/Manifold/SmoothEmbedding/LocalDiffeomorph.lean

6 files changed, 970 insertions(+), 10 deletions(-)
```

The deleted `Geometry/Manifold/LocalDiffeomorph/Ball.lean` was added by the old PR head and removed
by this repair, so it is absent from both the exact base and final target, as intended.

Source hashes are recorded in `final-audit.log`:

```text
9e66f12de4bc175cb539b1602a9dd2eeb89118b1cade86e7be9342333c4c38bc  Ball/Homeomorph.lean
f8492c6411960d1a3b159103c113f2eebe28af9baa49177c040d59078319d501  Boundary/BallExterior.lean
50f006672f62f98280ebc6770dbdde9a0e1ea7c858f08bbed11ea38bf3e46a3c  Boundary/BicollarSide.lean
e95d84c8a74b3504f37be670e3aaedae382de783a3b7efe8f0c30c1f8879308d  Boundary/BoundedBallExterior.lean
cf7cb5e088ba63b667e3f58780734be5c48a662baba2770842ac7a39e048f669  Instances/OpenBall/Diffeomorph.lean
48c9ecd8a80dc506376aa4761b505e2f1a64a208913e02bbae0216a8a51db51d  SmoothEmbedding/LocalDiffeomorph.lean
```

## Importer inventory and focused build

`importers.txt` was recomputed after import/file edits. Direct importer counts are:

- `Analysis.Normed.Module.Ball.Homeomorph`: 44
- `Boundary.BallExterior`: 3
- `Boundary.BicollarSide`: 2
- `Boundary.BoundedBallExterior`: 0
- `Instances.OpenBall.Diffeomorph`: 6
- `Geometry.Manifold.LocalDiffeomorph.Ball`: 0 after deletion
- `SmoothEmbedding.LocalDiffeomorph`: 19

The six non-deleted changed modules plus all direct importers give 74 targets in
`build-targets.txt`. Initial free space was 36 GiB; final free space was 27 GiB, so builds stayed
above the required 15 GiB threshold and never approached 10 GiB.

Command (with the 74 module arguments read from `build-targets.txt`):

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake build --wfail [74 targets]
```

Result: `Build completed successfully (23662 jobs)` with no warnings (`focused-build-final.log` and
`final-checks.log`). This was not a full-library build.

## Exact-base scoped lint

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake lint -- --base 3b8e3a1a5e2eba91c26ce3194549ead045dc29af
```

`local-sources: PASS`, all six headers conform, zero new dot-notation findings, and
`local-lint: checked 6 changed module(s), 341 declarations; 27 documentation checks; 0 docstring
terms; 13 environment linters` (`scoped-lint-final.log`).

## Module-system check

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env bash scripts/local-checks.sh module-system \
  --base 3b8e3a1a5e2eba91c26ce3194549ead045dc29af \
  --modules $S/changed-modules.txt --scoped
```

Result: `module-system: all 6 TauCeti module(s) opt into the module system.`
(`final-checks.log` and `module-system.log`).

## External consumers and source replays

All external consumers stayed in this report directory and used ordinary imports:

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true $S/RadiusBallConsumer.lean
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true $S/BoundedConsumer.lean
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true $S/SideBoundaryConsumer.lean
```

All three passed. They exercise the radius-`r` computation and bundled surjectivity/open-embedding/
local-diffeomorphism APIs, parameter identities, all four membership rules with bare `simp`,
arbitrary-dimension closed-ball lemmas, the general side construction and both derived exterior
boundary APIs, arbitrary-radius nonemptiness, and `0 < R` bounded radial smoothness.

Changed sources were also replayed during development with `-DwarningAsError=true`; see
`homeomorph-replay.log`, `openball-replay.log`, `bicollarside-replay.log`,
`ballexterior-replay.log`, and `bounded-replay.log`.

## Signatures, spans and axioms

`inventory.py` regenerated the exact-candidate inventory: 68 changed declarations including
proof-only changes, 57 public and 11 private. Maximum declaration span is 38 lines; zero spans
exceed 50 and zero source lines exceed 100 characters. See `declarations.tsv` and `inventory.log`.
All 57 public signatures were recomputed in `signature-report.log`; private signatures were checked
in source.

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true $S/Signatures.lean
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true $S/LocalAxioms.lean
```

Both passed. `local-axioms.log` contains 57 public native axiom reports, each exactly
`[propext, Classical.choice, Quot.sound]`. `final-audit.log` confirms zero `sorryAx`,
`native_decide`, `Lean.ofReduceBool` or `Lean.ofReduceNat` markers.

For completeness, the stock audit was attempted as

```sh
AXIOMS_ONLY_MODULES=$S/changed-modules.txt TMPDIR=$R/.scratch \
  python3 $R/.skill/tauceti-contribute/scripts/tauceti.py --repo $WT lake exe axioms
```

It stopped at import because the focused worktree has no root `TauCeti.olean`
(`native-checks.log`). Even with `AXIOMS_ONLY_MODULES`, that executable imports the root. No
full-library build was run to satisfy it; the successful native changed-module report above is the
focused alternative.

## Review wiring and whole-branch review

```sh
TC_REPO=$WT TC_MAIN=3b8e3a1a5e2eba91c26ce3194549ead045dc29af \
ML_REPO=$WT/.lake/packages/mathlib ML_REV=HEAD \
  python3 $S/review.py 94ef67eda34c23721c97b46e1e01e23f9c8a1119
```

`## Files` is nonempty and has the intended six-module scope (`review-candidate-6.log`). Earlier
candidate reviews are retained as `review-candidate-1.log` through `review-candidate-5.log` and
`review-wiring.log`. `SELF-REVIEW.md` records every candidate and every criterion in the required
order; `criterion-audit.log` records all 66 whole-file criterion reads.
`REVIEW-DISPOSITIONS.md` records the four findings and all analogous repairs.
`QUALITY.md` has declaration-specific Q1–Q5, actual reuse searches, checked counterexamples and
explicit `declined` items.

## Deliverables

- `INTERFACE.md` — exact pre-proof API and the documented successor-section refinement.
- `reuse-initial.log`, `reuse-final.log` — actual statement/name queries and hits.
- `REPORT.md` — this report.
- `QUALITY.md` — all 68 declaration-specific Q1–Q5 entries.
- `SELF-REVIEW.md` — iterative whole-branch review by criterion.
- `REVIEW-DISPOSITIONS.md` — findings and sibling dispositions.
- `target.diff`, `final-audit.log`, `final-checks.log`, `scoped-lint-final.log`,
  `focused-build-final.log`, `local-axioms.log`, `signature-report.log`,
  `declarations.tsv`, `importers.txt`, `build-targets.txt`, and three external consumers.
