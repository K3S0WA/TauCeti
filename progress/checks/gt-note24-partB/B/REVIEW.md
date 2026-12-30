# GT3.2.03–GT3.2.06 — coordinator acceptance

Accepted exact clean head `47b20af9761404d5ed9bde459c483d2190d635f0` on
`gt/smooth-family-topology`, with exact parent `addc90d241877d5c6b91cbe09b4d502bc85bd91c`.
The only change is the new 568-line `TauCeti/Geometry/Diffeomorphism/SmoothFamily.lean`, SHA-256
`8de3b583c2f8b8c118b6d46619e45688c626f192d9a01f09447f0431d8733895`.

`ofSmoothFamilyEquiv` has exactly the continuous smooth-adjoint codomain and both inverse laws.
The `exp(i|t|)z` family is continuous and excluded by right/left derivatives `i` and `−i`.
Coarseness uses the existing Whitney curry/evaluation and uncurrying APIs in the correct order.
The `k+1` reindexing gives the prescribed sine family, uniform compact-open convergence and
derivative `iz`; continuous first-derivative evaluation proves inverse non-continuity and strictness.

Independent warning-fatal source and ordinary-import consumer replays passed. All 29 public and
10 consumer axiom outcomes use only `propext`, `Classical.choice`, and `Quot.sound`. The 10,336-job
build, exact-base scoped lint (72 declarations/13 linters), native 72 declarations/zero violations
across 7,192 dependency modules, and focused module-system check pass. Declaration spans are at most
48 and lines at most 100. Open-PR coverage is explicitly scoped rather than exhaustive.

No GT3.2.14, §3.3, #285, other roadmap row, full-library build, full verifier, push, PR, issue,
comment or external CI was used. Bundle 3 has not started; GT3.1.06–GT3.1.11 remains active.
