# GT1.2.02 Direction A — delivery review

Both compactness candidates were independently accepted. Their four-line theorem and proof are
identical; only the docstring differs. A (`004d5f59e63e05ab3f2fb6de42ec61b3478e47b7`) was selected
because its PUnit consumer proves both nonemptiness and compactness and its failed global-instance
formulations are documented in `HELP.md`. B remains an equivalent local alternative and is not
stacked.

A's independent replay, **10,962-job** named build, generic and nonempty-PUnit consumers, and native
check (**34 declarations, zero violations**) all passed. Its fresh detached full verifier passed all
six stages: cache-mathlib 6s, cache-tauceti 10s, build 148s, test 49s, lint 339s. Receipt
`004d5f59e63e-20261222T065723-4_d7idll` is `ok=true`, `complete=true`, `dirty=false`, names exactly
`TauCeti.Geometry.Manifold.Boundary.BallExterior`, and records 79,803 module opt-ins. This is
complete local verification, not external CI.

Final tree is `bceea25ea806994eba27277110b3e81dac0a3969`. Patch SHA-256 is
`ba0c53b0e1dc8a887768bd3a4d54a239670cf8b7af10ca769d5164754b3c4ae6`; index-only reconstruction
reproduced that tree. The validated PR description SHA-256 is
`1410e250c5f1fbc0f72cd2cefdc821f47e30f8237fb79bb4cab215a4c25f0969`.

All six target artifact parts were preserved before removing only the rebuildable full-build tree;
free space was restored from 5.9 GiB to 62 GiB. Evidence: `gt-1.2.02-a-post-receipt-cleanup.log`.
No push, PR, issue, comment, external CI or `SUBMISSIONS.md` entry was made.
