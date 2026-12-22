# GT1.2.08 Direction A — delivery review

Both boundary-sum candidates were accepted after B removed its independent GT1.2.04 declaration.
A (`25a9f5b70dec6607beb369f754197301a4a00a32`) was selected: it is one direct 947-line module,
while B (`adee61b2a3c5cf73d523025392c920d73ae1b652`) changes three modules with 1,170 insertions
and has a multi-commit repair history. B remains an accepted local alternative and is not stacked.

A's independent replay, **10,980-job** build, ordinary two-component consumer, direct axiom reports
and native check (**132 declarations, zero violations**) passed. Its full verifier then passed all
six stages: cache-mathlib 5s, cache-tauceti 8s, build 153s, test 48s, lint 447s. Receipt
`25a9f5b70dec-20261222T151752-04xqoho5` is `ok=true`, `complete=true`, `dirty=false`, names the
exact selected module and records 80,241 module opt-ins. This is complete local verification, not
external CI.

The verifier began with 76.587 GiB free and had a one-minute watchdog; its lowest reading was
19.540 GiB. Despite the explicit intention to use a background job, the invocation was again made
in the foreground; this repeated process failure is recorded in MISTAKES.md entry 207. Target
artifact families and the receipt were preserved before the full-build tree was deleted.

Final tree is `c9f42cf7e5dc927aaff994fd27889f9d4627ba0f`. Patch SHA-256 is
`aa290552b6353a2f8a77a10a6434df763e516b6fcda31992b0519a2d9078d40e`; index-only reconstruction
reproduced that tree. The Q1–Q5 PR description validates `description OK`; its SHA-256 is
`babccd4d863b4f83c75d15dbec6c7c9679726b1434d1f3a7d985c5563744131d`.

Cleanup removed GT1.2.08 build/replay outputs, three clean worktrees already on the fork, and the
unused rc1 toolchain. Active delivery/new-run pins are rc2; the rc2 toolchain, shared package
caches, source refs, receipts and every backup bundle were preserved. No push, PR, issue, comment,
external CI or `SUBMISSIONS.md` entry was made. This is a complete local delivery package only.
