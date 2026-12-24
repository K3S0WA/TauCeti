# MC §3.3.2 Direction B — integrated replay

The accepted B files were integrated unchanged as `b7337f924e500764bee7107af237fd938266c821`
on `programme`. The integrated `TauCeti/` tree is byte-identical to candidate `d3cfec5930`.
The dedicated clean worktree passed the **4,580-job --wfail** four-module build, all four
warning-fatal source replays, the ordinary-import public API and axiom reports, independent
actual-square/orientation/localization/properness consumers, and native LocalAxioms
(**149 declarations/zero violations**). The final run printed `INTEGRATED REVIEW CHECKS PASS`.

Candidate exact-base lint had already passed with **148 declarations/13 linters/no findings**;
the integration introduced no TauCeti change. An initial one-second integration invocation was
killed before completion and the complete rerun passed, as recorded in MISTAKES.md entry 300.
No candidate source was altered. No full verifier, external CI, push or PR is claimed.
