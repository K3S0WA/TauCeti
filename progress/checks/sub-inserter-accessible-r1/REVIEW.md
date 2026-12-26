# `pr/sub-inserter-accessible-r1` — coordinator acceptance

Exact head `bfba93d627e628beb1f5ab13a2b49a46fa9c3366`, over upstream
`c7483bbfab1e53caab482e0efec3939a7ed90ee5`. The original submission commit
`bb61ae844dba3de3a814053820efac70dc70fed0` is preserved unchanged as an ancestor.

The two accessibility modules now live under `Inserter/Accessible/`; generic smallness facts are
in `Inserter/Small.lean`, and `Functor.exists_common_stage` is public for an arbitrary object in
`Presentable/Dense.lean`. Empty-family finality uses `exists_family_maps`; underlying
coequalization uses `IsCardinalFiltered.coeq`; uniformization and common regular-cardinal bounds
use the canonical pair APIs. The two unconditional accessibility results are instances, naming
is predicate-first, the object-level projection equation and required attribution are present,
and the corrected Q3 dispositions explicitly cover nonemptiness, accessibility and local
smallness.

The earlier Q5 rejection was repaired without changing the mathematical statement:
`exists_common_pentagon` now has declaration-to-next-declaration span **49**, not 55.

Independent exact-head checks:

- Four-file **+635/−0** scope, clean tree, source hashes and forbidden/removed-construct scans.
- Four-module `--wfail` build: **2,638 jobs, pass**.
- All four exact-source warning-fatal replays and the external ordinary-import consumer: pass.
- Nine principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **38 declarations, zero violations**.
- Exact-base scoped lint: **38 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`: pass; declaration-span maximum **49**; branch-local stale-import scan:
  pass.

Coordinator evidence and complete logs are in
`.scratch/coordinator-review-smy4mm6o6-m1-r2/`. No full verifier, full-library build, external
CI, push, PR, issue or comment is claimed. Claude will push the accepted branch to TauCeti#71118.
