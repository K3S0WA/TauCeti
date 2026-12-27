# Second-note A — `pr/sub-ball-exterior-r2` preflight (TauCeti#70405)

Read `omm/claude-notes:NOTES.md` at `d2bf9cdbce342aef7f29bbb28e07d5f61f3148d0`, second note
section A and rules 78–81, and the five inline review findings on TauCeti#70405. Also read
AGENTS.md, progress/RULES.md (especially the permanent #285 collar/gluing exclusion),
progress/MISTAKES.md and the previous repair gates.

Worktree: `verify-ball-exterior-compact-full` (reused clean inactive checkout; no new multi-GiB
checkout). Branch: `pr/sub-ball-exterior-r2`.
Starting head: `50a4fbd34cf2534d48b41206531178d9e1361f5e`.
Newest upstream main at allocation: `017645e1e702a05c75900a92601120c608b8fde3`.
Accepted #70406 head for final compatibility: `35da391c373cdcbb2434f0ecb4a89000d5fbbc58`.
First merge exact upstream main and commit the merge before repair edits. Original
`pr/sub-ball-exterior` and all previous repair refs are immutable.

Required repairs, from the note and all five review rubrics:

- `Boundary/BallExterior.lean`: remove `@[expose]` on `ballExteriorBoundaryDiffeomorph` and
  `ballExteriorChartedSpace`; if a consumer needs reduction, provide a named characterization
  lemma instead. Make `exists_invFunOn_sphereBicollar_boundary` and
  `contMDiff_invFunOn_sphereBicollar_boundary` private. Change nothing else in this file because
  #70406 also edits it. At the end run
  `git merge-tree --write-tree --name-only HEAD 35da391c373cdcbb2434f0ecb4a89000d5fbbc58`
  and require a conflict-free result; do not merge or change #70406.
- `BoundedBallExterior.lean`: move the open-ball block at lines 48–208 and
  `univBallToOpenBall_image_sphere` to general modules. Current main already has
  `Analysis/Normed/Module/Ball/Opens.lean` and `Ball/Homeomorph.lean`; extend them canonically.
  `Geometry/Manifold/LocalDiffeomorph/Ball.lean` is absent and may be added for
  `isLocalDiffeomorph_univBallToOpenBall`. Use `[NormedSpace ℝ E]` wherever no inner product is
  used, and `[InnerProductSpace ℝ E]` only where required.
- Parameterize the exterior construction and bounded radial API by smoothness `k`, rather than
  hardcoding `∞`; use `1 ≤ k` only where needed and specialize the smooth case. Preserve the
  intended mathematical statements and consumers.
- Add `@[simp]` to `mem_imageOpenUnitBall_iff` and `boundedRadialBicollar_apply` if the linter
  agrees. Replace the four membership `change` steps by explicit membership rewrites. Prove the
  dimension `Fact` inside `isLocalDiffeomorph_boundedRadialBicollar` rather than taking it as an
  argument.
- Remove roadmap-relative wording from module/declaration docstrings; describe the mathematical
  parameters directly. Prove nothing about collars beyond what is on main. If a finding is wrong,
  document the exact reason in QUALITY.md rather than silently ignoring it.

Gate on the final exact committed clean head: every changed module with `--wfail`, every changed
source with warning-fatal replay, exact-merged-base lint, native LocalAxioms, ordinary-import
consumers for the moved open-ball API, bounded radial/exterior statements and private/public
interface boundaries, principal standard-only axiom reports, actual long lines, declaration spans
≤50 and Q1–Q5. Keep only `TauCeti/` changes, ≤3,000 additions and new files <1,250 lines. No
library Consumer/Checks/Examples file or anonymous example, sorry, new axiom, native_decide or
set_option. Use the pinned wrapper with absolute paths and TMPDIR=repo/.scratch. Require 15 GiB
before every build/replay and never below 10; one build at a time in this worktree with a proper
long timeout/background job. No full verifier, external CI, push, PR, issue, comment or immutable-ref
edit. Commit and report exact merge base/head/files/checks/final merge-tree and remaining gaps.
Coordinator independently verifies, records and refreshes the safety bundle before WFS §3.3.2.
