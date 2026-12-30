# GT3.2.14 — parked with a partial boundaryless helper

**Status: parked with a partial helper, not finished and not part of the claim.** The launch was
contrary to note 24 A.3, which expressly lists GT3.2.14 and all §3.3 rows as not to be started.
Keep this branch unchanged; start no further work on it or on §3.3.

Accepted **only as the preflight's largest genuine sorry-free helper**, not as unrestricted
GT3.2.14. Exact clean head `d2866371464333ec57567c4a914642a8e70a0077` on
`gt/smooth-families` has exact parent `2e8097d2d16d530eb1a2fa9bb49bb23b7007f055` and adds only
`TauCeti/Geometry/Diffeomorphism/SmoothApprox.lean` (592 lines), SHA-256
`f485771eba2ec24e7b7649618536a6b7e356764cab7c387d5981507b2abf6ca7`.

For compact boundaryless `P` and `M`, the construction produces a genuine
`ContinuousMap.Homotopy` in the weak-Whitney diffeomorphism space to
`Diffeomorph.ofSmoothFamily`, with every slice diffeomorphic and the final family jointly `C^∞`.
Finite-atlas `C¹` estimates keep the affine path in an open range neighborhood, tubular retraction
and the `C¹`-to-`C∞` upgrade preserve diffeomorphisms, both endpoints are proved, and empty `M` is
handled separately. The ordinary-import circle consumer instantiates the main theorem.

The 11,684-job build, exact-source and consumer warning-fatal replays, exact-base scoped lint
(54 declarations/13 linters), native 56/0 and module-system checks pass. Declaration spans are at
most 45 and lines at most 100. The generated names in the principal axiom output are private
upstream theorems, not new axioms: coordinator environment inspection reports
`axiom=false, theorem=true` for both families. Native scoped auditing reports zero violations.

## Unrestricted target remains open

The roadmap does not impose boundarylessness, so unrestricted GT3.2.14 is **not complete**. The
present `isOpen_range_toContMDiffMap` and `dense_setOf_contMDiff` APIs require boundaryless
models. On `[0,1]`, `x ↦ x − εx²` is `C¹`-close to the identity but not surjective for positive
ε, showing why the current open-range route does not extend directly. A boundary/corner open-range
and strong-density API is still required. No collar/gluing workaround or weakened full-target
statement was introduced.
