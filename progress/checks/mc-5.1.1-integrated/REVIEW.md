# MC §5.1.1 — combined integration verified

Integrated head: `21834f559311c84570a47752dac0fd181bfe17f4`, directly over the right-half record
commit `a87d8f092c1c0aba3ac88d58abc5d85fb06a9a20`. It contains the unchanged accepted right source
(SHA-256 `a1ebf4d31f9a674caadd4fdabe75cc1dbdc3f3ade4ec783983ddff9d12f3c7b6`) and left source
(SHA-256 `b06d46ca1089a7aa6baf52b4f6a73089f802fe3ee786f5e285edcb84a5ffbac2`).

The integrated worktree passed a 1,852-job `--wfail` build of both core modules and direct
warning-fatal replays of both cores and both consumers. PublicAudit has 14 standard-only principal
axiom reports; the right consumer has 7. Native LocalAxioms passes 21 core declarations with zero
violations. Exact-base scoped lint checks the two core modules and the two consumer modules: 70
declarations, 13 environment linters, no findings. The test-only consumer copies were removed after
checking; the integrated head and branch are clean.

The root programme `--wfail` attempt was not used as evidence because it replayed pre-existing
Mathlib bibliography warnings. The final integrated worktree build itself used `--wfail` and passed.
The default full verifier and whole downstream suite were not run. No push, PR, issue or comment is
claimed. MC §5.1.1 is now proved; MC §4.2.4 is next.
