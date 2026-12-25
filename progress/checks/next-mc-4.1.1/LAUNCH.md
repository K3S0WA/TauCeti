# MC §4.1.1 launch refresh — 2026-12-25T03:15Z

The first ordered submission batch is complete and backed up. Current upstream main is
`42c232351753f8efa24db70069ad189c0c6b22a0` (2026-12-24T19:58:16Z), and canonical roadmap
`66626b19b0dd0aeaee7f74f4e68da709c6ed1dd1` preserves the statement and the exact
`HomotopicalAlgebra.IsAccessibleModel` signature: local presentability plus an accessible
functorial-factorization middle-object functor for each of the two WFS classes.

Fresh exact open-PR searches for `"IsAccessibleModel" "cofibrantly generated"` and for combinatorial
accessible model categories returned zero with `incomplete_results=false`; raw responses are in
`api/open-pr-accessible-model.json` and `api/open-pr-combinatorial-accessible.json`. Claim #7256
covers this target. ReedyCategories #8241 is a different target and remains excluded.

Both previous worktree heads are in the verified bundle. Reusing them sequentially:
- Direction A: `pr/accessible-model` in `verify-transfinite-projective`, direct predicate/class formulation.
- Direction B: `al/accessible-model` in `verify-transfinite-projective-alt`, named-data construction.

The task named base `d3097d08ba46556709a7edbd19ba0612627d4c0b`; the allocated worktree heads are
actually `abbcda3a66e45db8a7206590767d51e0887ca621` because the launch record was committed before
the branches were created. The latter adds only this launch record and does not change Lean sources.
Both use Lean 4.38.0-rc2 and Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Disk at allocation
is 16 GiB free. Two Kimi/max members, 400 steps each and 720 minutes. No full verifier, push, PR,
issue or comment.
