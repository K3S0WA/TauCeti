# MC §3.3.3 Direction A — integrated replay

The accepted A files were integrated unchanged as `b69eacc69ed506833a8419e08ffe302403782437`
on `programme`. The integrated `TauCeti/` tree is byte-identical to candidate `7927041cebfd`.
The replay passed the **4,574-job --wfail** two-module build, both warning-fatal source replays,
ordinary-import public API and axiom reports, independent full-resolution and both-leg consumers,
and native LocalAxioms (**50 declarations/zero violations**), printing
`INTEGRATED REVIEW CHECKS PASS`.

The first attempt in the main checkout used its older incomplete Lake cache and replayed dependency
modules with bibliography warnings under `--wfail`. The corrected harness asserts integrated/A
source equality and runs in A's verified build environment. MISTAKES.md entry 302 records that
cache/harness issue; it is not a proof failure. No candidate source was altered. No full verifier,
external CI, push or PR is claimed.
