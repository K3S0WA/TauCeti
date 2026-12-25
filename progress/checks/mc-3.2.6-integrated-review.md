# MC §3.2.6 Direction A — integrated replay

The complete accepted WellOrder directory, including the preserved WIP and A's four new modules,
was integrated unchanged as `521417f333777212302f41f3c065d2ca6b3e4493` on `programme`.
All eleven files are byte-identical to candidate `e877537175`.

The integrated replay passed the **2,364-job --wfail** eleven-module build, all eleven warning-fatal
source replays, the ordinary-import public API and 14 allowlisted axiom reports, independent `Fin 2`
and empty-order consumers, native LocalAxioms (**494 declarations/zero violations**), focused
eleven-module `isModule`, actual long lines and conservative spans at most **49**. The concrete
consumer dependency build also passed **4,120 jobs** after the finished-output cleanup removed its
stale artifact. No full verifier, external CI, push or PR is claimed.

The initial seven-file patch omitted three preserved WIP base files that were absent on
`programme`; integrating the complete eleven-file directory corrected this scope issue. The initial
public replay also needed the KInjective dependency rebuilt after cleanup. These are recorded in
MISTAKES.md entries 304 and 306, not as proof failures.
