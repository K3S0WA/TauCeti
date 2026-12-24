# MC §3.3.5 Direction A — integrated replay

The accepted A changes were integrated unchanged as `740823cbd303eac652ae356f416bad0294ce0350`
on `programme`. The integrated `TauCeti/` tree is byte-identical to candidate `9b76bcb188`.
The replay passed the **4,586-job --wfail** six-module build, all six warning-fatal source replays,
ordinary-import public API and axiom reports, independent one-sided consumers and retained
two-sided API, and native LocalAxioms (**260 declarations/zero violations**), printing
`INTEGRATED REVIEW CHECKS PASS`. The first native-log regex expected two rather than six changed
modules; MISTAKES.md entry 303 records that harness-only correction. No candidate source was
altered. No full verifier, external CI, push or PR is claimed.
