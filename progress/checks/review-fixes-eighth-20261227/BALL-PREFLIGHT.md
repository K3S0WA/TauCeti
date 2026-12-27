# Eighth-note A.2 — ball-exterior boundary-sum r2 preflight

Read `omm/claude-notes:NOTES.md` at `8ced2fb77c3997991f5d8b0cdd2ce575c766da93`, eighth note
section A item 2 and ninth-note rules 71–75. Also read AGENTS.md, progress/RULES.md (especially the
permanent #285 collar/gluing exclusion), progress/MISTAKES.md and the fifth note section A.

Worktree: `verify-ball-exterior-boundary-sum`.
Branch: `pr/sub-ball-exterior-boundary-sum-r2`.
Starting r1 head: `98307def922b26dc8c7a1fcf9680eb199c755a41` (TauCeti#70406).
Newest upstream main at allocation: `017645e1e702a05c75900a92601120c608b8fde3`.
TauCeti#70405 exact head for compatibility: `50a4fbd34cf2534d48b41206531178d9e1361f5e`.
First merge the exact upstream main into r1 and commit the merge before repair edits. The original
`pr/sub-ball-exterior-boundary-sum` and immutable r1 ref must not be changed.

Required repair, only sharing existing mathematics and proving no new collar or gluing result:

- `Boundary/BallExterior/BoundarySum.lean` lines 65–400 duplicate private chart lemmas from
  `Boundary/BicollarSide.lean`: `collarPiece`, `collarChart`, their `spec`, `apply`, `symm_apply`,
  source and target lemmas. Make one version, not a second specialization with the sphere and
  `sphereBicollar φ r` in place of `N` and `b`.
- The collar half of `BicollarSide.lean` does not use the ambient manifold charts. State that half
  without those charts, make it importable, and consume it in `BoundarySum.lean` with
  `N := sphere 0 1`, `b := sphereBicollar φ r`, and `C := ballExterior φ r`. Preserve all existing
  consumers and public statements; do not create compatibility aliases or duplicate chart APIs.
- Generalize `isLocalDiffeomorph_sphereBicollar` in `Boundary/BallExterior.lean` to any target model
  and use it, and use the corresponding openness lemma there. Keep the edit to
  `Boundary/BallExterior.lean` as small as possible because #70405 edits that file too.
- After the final commit, run `git merge-tree --write-tree --name-only HEAD
  50a4fbd34cf2534d48b41206531178d9e1361f5e` and require a clean, conflict-free result. The base
  r1/#70405 preview already returned no conflict at tree
  `824114c8dc83bc5a3bc60539288155837c887019`; repeat it on the actual final head and preserve the
  output. Do not change #70405 or merge it into the PR.

Gate on the final exact committed clean head: every changed module with `--wfail`, every changed
source with warning-fatal replay, exact-merged-base lint, native LocalAxioms, ordinary-import
consumers including the shared chart API and boundary-sum statement, standard-only principal axiom
reports, actual long lines, declaration spans <=50, and Q1–Q5. Keep only `TauCeti/` changes, at most
3,000 additions, and new files <1,250 lines. No library Consumer/Checks/Examples file or anonymous
example, sorry, new axiom, native_decide or set_option. Use the pinned wrapper with absolute
worktree/consumer paths and TMPDIR=repo/.scratch. Require 15 GiB before every build/replay and never
below 10; run only one build at a time in this worktree and use a proper long timeout/background job.

No MC §4.2.3, Reedy, collar/gluing proof, full verifier, external CI, push, PR, issue, comment or
change to immutable refs. Commit and report exact merge base/head/files/checks/merge-tree output and
remaining gaps. Coordinator independently verifies, records and refreshes the safety bundle.
