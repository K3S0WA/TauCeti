# MC §3.2.7 Direction A — integrated replay

The exact accepted files were integrated unchanged as `dd374a593e3ebfc89dd5b001d473e0a8d8ba2168`
on `programme`. Member and integrated hashes are identical: `ee47a027…` and `3c2038b9…`.
The dedicated clean integration worktree passed exact hashes/scope, actual long lines, the
**4,540-job --wfail** build, both exact-source warning-fatal replays, **16** ordinary-import
signatures/axiom reports (only propext, Classical.choice and Quot.sound), independent forward and
backward rectangle consumers, native LocalAxioms (**71 declarations/zero violations**), focused
module-system checking, exact-base scoped lint (**70 declarations/13 linters/no findings**) and
conservative spans at most **27**. The final job printed `COORDINATOR REVIEW CHECKS PASS`.

The initial integration harness stopped because the evidence directory made the main tree dirty;
the dedicated worktree fixed that. A later invalid one-millisecond invocation did not execute, and
two foreground 25-second launches timed out during lint before the complete 3,600-second run
passed. MISTAKES.md entry 297 records these coordinator workflow errors. They are not source or
proof failures. No full verifier, external CI, push or PR is claimed.
