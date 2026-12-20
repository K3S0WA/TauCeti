# Primary second-note update — 2026-12-20

Fetched fork `claude-notes` using `github_fetch`, exact object
`b27dbc03c80844faff533c2c1387b663514d2723`. The applied primary text is
`git show omm/claude-notes:NOTES.md`, section **2026-12-20 (second note)**.

## Applied A: disk-space and worktree lifecycle

`progress/RULES.md` now requires before every build, replay, or verifier run:

* `df -h` plus a log of the actual free-space reading;
* at least 60 GiB free; below that, stop and clean completed/staging output first, aiming for
  100 GiB, without deleting shared caches or a live run's artifacts;
* right after the run's receipt or accepted replay is pushed, remove its worktree, staging
  directory and own build outputs, while retaining its branches, commits and receipts;
* an explicit stall-start and work-resumption record in `progress/LOG.md`;
* a second actual free-space reading after cleanup.

The unpublished AL worktree is not removed merely because its receipt passed: its public branch
remains unconfirmed. The shared Mathlib cache, shared Tau Ceti build cache and pinned toolchain
are not candidates for deletion. Any cleanup of a completed run happens only after verified
publication of its receipt, and after checking that no live member depends on its artifacts.

## Applied B: Quillen round 1 general checklist

Section 6 of `RULES.md` now carries requested rules 7–14: class-valued results are instances
unless genuinely unable to synthesize safely; general facts are proved once under weakest
hypotheses and specialized; no anonymous library `example`; functor/adjunction namespaces for dot
notation; docstrings begin with the claim; Over/Under/other duals are covered or exclusions
explained; documented `_def`/`_eq`/`_iff` APIs replace bare definitional unfolding rather than
merely commenting on it; and every PR includes all five Quality pass entries next to its receipt.

The coordinator must apply these fourteen rules and the earlier six to every future `pr/` branch
before adding it to `progress/SUBMISSIONS.md`. Already-listed immutable branches are not changed
unless a primary note explicitly requests that exact change. Notably, Q1 is a Mathlib-duplicate
check, Q2 checks Tau Ceti duplicates on current main and open PRs, Q3 supplies real counterexamples
for retained hypotheses or an explicit declined justification, Q4 audits section variables, and Q5
checks every proof has at most 50 lines (or records a genuine declined remainder).

The separate `pr/quillen-adjunctions-r1` remains based on `54d9c065e3`, on the old 4.37.0 pin;
original `pr/quillen-adjunctions` and AL `pr/accessibility-completeness` are untouched. Members
' reported proofs and their instance/bare-definitional-equality checks are not accepted without
coordinator replay. No PR, issue, review comment or upstream CI result is implied by this record.
