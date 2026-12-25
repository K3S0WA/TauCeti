# Accepted non-strict hom bound and right-lifting presentation

Accepted clean head `86a175ce625908e71d2fff884d3231d844af3ee5` on
`pr/cardinal-hom-bound-le`, three commits on allocated base
`9dff0d6ae301400ef6b9519cfd9f56e77dc5e523`: 366 additions in `HomBound.lean`,
`HomBoundLifting.lean`, and `HomBoundChecks.lean`.

The proof uniformizes a small strong generator's lifted coyoneda functors, obtains non-strict
growth bounds on presentable objects, and lifts them through bounded colimit presentations by
injecting homs out of a colimit into the product of component hom types. It proves the exact
existential regular threshold and `Cardinal.mk (X ⟶ Y) ≤ μ ^ lam`, not Simpson's refuted strict
statement. The right-lifting assembly then upgrades the non-strict estimate at `lam` into a strict
bound at `(2 ^ lam)⁺`, without leaving the general hom estimate as an assumption or inferring
strictness from `≤` at the same cardinal. Ordinary-import Type consumers cover both results.

Independent coordinator replay confirmed exact three-file scope and passed actual `long_lines.py`,
the 2,646-job `--wfail` build, all three warning-fatal replays, native LocalAxioms **14/0**, 14
standard-only axiom reports, focused isModule **3/3**, declaration spans, and exact-base scoped
lint **14 declarations/13 linters/no findings**. Initial whole-library module-system, relative-path,
and documentation-count harness assertions were corrected; the final receipt passes.

This closes the non-strict algebraic hom-estimate gap only. Corollary 8.7.7, Proposition 9.9.3 and
the full PGM theorem remain open. No full verifier, external CI, push or PR is claimed.
