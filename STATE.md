# Stage 1 recovery state — 2026-12-17T10:35:46+00:00

## Branches and runs

- Main checkout: `programme`, last target commit `fef1ec7b03d8ace7df0dc4e651f1b5bfa5226a5a`.
  This worktree is `wip`; nothing here counts as proved.
- Proof run `smxre905c` ended solved: MC §2.1.1 and WFS §2.1.1 accepted.
- Independent statement run `smxresaiq` ended solved with two accepted interpretations. Their reports
  are in `stage1/checks/`; all five completed targets are statement checked.
- The five target commits were individually pushed on `programme`, ending at `fef1ec7b03`.
- Full scoped verify is running in detached worktree `.scratch/verify-tree` as job `jmxrfb31x`.
  Its `TauCeti/` tree exactly matches `programme`; `progress/` was removed only in that disposable
  worktree because the helper rejects non-PR files. An earlier job failed only that precheck.

## Module state

- WFS §1.1.1: built, statement checked, commit `108a7886ba`.
- MC §2.1.1: built, statement checked, complete definitions/equivalences, commit `1c26d71c37`.
- WFS §2.1.1: built, statement checked, local NOT-FOR-SUBMISSION duplicate, commit `697f222a66`.
  Replace by upstream PR #59133 after it lands; do not submit this local proof separately.
- WFS §2.1.2: built, statement checked, commit `b0310efd73`.
- MC §4.2.1: built, statement checked, commit `fef1ec7b03`.
- MC §4.2.2: ready to start after verification. Beke Thm 1.7/Lemmas 1.8–1.9 and HTT A.2.6.10 are
  read; no existing dense-generating-set abstraction was found in pinned Mathlib.

## Next actions

1. Read job `jmxrfb31x`; record PASS or repair the exact failure in a new target-specific commit.
   Do not claim scoped verification until the receipt actually says so.
2. Start the Smith proof run with two members using genuinely different approaches if feasible.
   Keep the exact Suggested.lean statement. Build the generated modules before asking members to
   import them into new files.
3. Preserve one commit per target on `programme`; record progress separately. Keep the Q3 point for
   dropping smallness in `solutionSetConditionAt_of_isSmall` as `declined` unless a real counterexample
   is found. No steering branch existed at either milestone.
