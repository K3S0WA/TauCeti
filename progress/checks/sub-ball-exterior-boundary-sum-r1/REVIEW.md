# `pr/sub-ball-exterior-boundary-sum-r1` — coordinator acceptance

Exact head `98307def922b26dc8c7a1fcf9680eb199c755a41`, over upstream
`c7483bbfab1e53caab482e0efec3939a7ed90ee5`; original `pr/sub-ball-exterior-boundary-sum` remains
`d79b7326604fa226583dc5c79a01c8616bb9352a`.

Only the new module moved, to `Boundary/BallExterior/BoundarySum.lean`;
`Boundary/BallExterior.lean` is unchanged for TauCeti#70405. The module credits the existing
construction, removes duplicate chart/sphere APIs and unused imports, and exports the smooth
subtype inclusion. Ambient-boundary nonemptiness is removed from the diffeomorphism and its four
computation APIs. `nonempty_boundary` needs only `hφ`, `hr`, `hφi` and `hX`, with a direct
`mem_boundary_ambientPoint` witness. Explicit chart lemmas and factored calculations replace the
flagged unfolding and rewrite chains.

Independent exact-head checks:

- One-file **+1008/−0** scope, clean tree, source hash and protected-file/forbidden scans.
- One-module `--wfail` build: **11,896 jobs, pass**.
- Exact-source warning-fatal replay and ordinary-import consumer: pass.
- Eleven principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **136 declarations, zero violations**.
- Exact-base scoped lint: **132 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`: pass; declaration spans at most **50**.

The coordinator initially started a duplicate build while the member was rebuilding, then stopped
it to avoid resource contention. The member's single-build retry passed all 11,896 jobs, and this
independent single-build gate also passed; the transient dependency failure was not a candidate
source defect. MISTAKES.md entry 347 records the process correction.

Coordinator evidence is in `.scratch/coordinator-review-smy4ovz64-m2/`. No full verifier,
full-library build, external CI, push, PR, issue or comment is claimed. Claude will push the
accepted branch to TauCeti#70406.
