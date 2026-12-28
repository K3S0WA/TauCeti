# Coordinator review — `pr/sub-ball-exterior-r3`

## Exact state and scope

Branch `pr/sub-ball-exterior-r3` starts from public #70405 head
`06095834422c706533715fe2dfa49f190d2639e1` and merges current upstream main
`889d196cf3a0de6adc10f4af973ade7627be7052` as
`dd26dc68365111eccbb57cb23c9f3a6e95bd9d29`. The accepted repair commit is
`b215155384b0bac8d1bb5a0cd0a0779138739fe6`, directly over that merge. The worktree is clean.
Only five existing modules change, **+230/−286**:

- `Analysis/Normed/Module/Ball/Opens.lean`, SHA-256
  `1aae28c0653bd8300bbe8efe4663fbf93d3d04da154b7f3b6c971cf79105db83`;
- `Analysis/Normed/Module/Ball/Homeomorph.lean`, SHA-256
  `fca4fa84a7cadccd89321fa969638d8a96cac905ec710c15adb73e427f5be1cc`;
- `Geometry/Manifold/Boundary/BallExterior.lean`, SHA-256
  `9225559a028466a753362a72c78902476a7c58e20a0cc9305d3568f5fabf3768`;
- `Geometry/Manifold/Boundary/BoundedBallExterior.lean`, SHA-256
  `9dc083af87ffc7d7807b4cdf4d2558d39cfe7f9cad07b4b4c5393d2925f25230`;
- `Geometry/Manifold/LocalDiffeomorph/Ball.lean`, SHA-256
  `cda11915c3af0aebb3a0112462e4c2cb20f58fabb1ea754a5ecb5aed10754b2f`.

`BoundarySum.lean` and all #70406 content are unchanged. The public #70405 ref remains at
`06095834422…`; no push or new PR was made.

## Repair audit

The image definitions and their non-radial lemmas now work in every dimension. The radial map,
zero slice and bicollar statements remain in dimension `m + 1`. The public charted-space API uses
`[NeZero n]` and `1 < R`, with no `δ` or `hn`. Its four public theorems use a private `rfl`
successor equality with `rw`/`exact`; the five successor declarations are private and inaccessible
in the negative consumer. No `BoundarylessManifold` variable or `omit` line remains in the bounded
module; instances are declared locally where used.

`mem_openBall` and `openBall_zero_one` are present and used. The three annulus declarations are
removed. The two radial lemmas moved to `Homeomorph.lean` as
`norm_univBallToOpenBall_exp_unitBallParameter_smul` and
`time_nonneg_iff_one_le_norm_univBallToOpenBall`. The common positivity and radial setup is
factored through private lemmas. `LocalDiffeomorph/Ball.lean` builds without the former
`import all`. The requested formulas, dimensions, radii and documentation are present; proof-hint
and emphatic wording was removed. No new collar, gluing, connected-sum, or boundary-sum result was
introduced.

The mathematical construction is unchanged. Only presentation, generalization of the image API,
and the new public wrapper were altered. No statement or correctness gap was found.

## Exact-head gate

All checks are fresh on `b215155384b…`, with logs in `coordinator/`:

- **12,078-job** warning-fatal five-module build and all five direct warning-fatal source replays;
- ordinary-import consumer with general APIs and a concrete one-dimensional chart, **27**
  standard-only axiom reports;
- negative consumer: all **11** private/deleted names inaccessible;
- native LocalAxioms: **241 declarations, zero violations**;
- focused five-module module-system check;
- exact-base scoped lint against `dd26dc683651…`: **234 declarations, zero new findings**;
- source guards, exact five-file scope, `git diff --check`, long lines and declaration spans:
  every new or changed declaration has span at most **28**. The inherited
  `ballExteriorBoundaryDiffeomorph` span 51 is unchanged from the base;
- duplicate search against current upstream and pinned Mathlib found no competing new-name
  implementation.

Q1–Q5 covers all **51** added or changed declarations in `QUALITY.md`, including private helpers.
Numerical hypotheses have explicit counterexamples; structural hypotheses have specific `declined`
reasons. No full verifier, external CI, push, PR, issue, comment or publication is claimed.
