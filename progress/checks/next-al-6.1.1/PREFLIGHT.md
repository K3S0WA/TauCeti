# AL §6.1.1 preflight — the cardinal-free accessible limit theorem

- **Target.** For accessible categories and accessible functors, prove that the inserter, equifier,
  categorical pseudopullback, and all six Layer-5 categories of (co)algebras for accessible
  (co)pointed endofunctors and (co)monads are accessible, and that their projections and forgetful
  functors are accessible. (Pos, Cor. 9.2, p. 28; Makkai–Paré, Thm 5.1.6.)
- **Base.** `c444a7adfe2e54e33b086c00d3ec8a8e5a851e48`, including integrated MC §3.2.2 and
  all statement-checked AL prerequisites. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Allocation disk reading: 39 GiB free.
- **Full scope.** Ordinary inserter and projection; ordinary equifier and inclusion; the actual
  `CategoricalPullback` and both projections; endofunctor algebras and coalgebras; pointed-endofunctor
  algebras and copointed-endofunctor coalgebras; monad algebras and comonad coalgebras; and all six
  forgetful functors. Do not omit a family or merely reprove the existing `(κ, λ)` statements.
- **Cardinal-free conclusion.** Public main results must use `IsAccessibleCategory` and
  `Functor.IsAccessible`, without residual `κ`, `λ`, `(κ, λ)` or presentability hypotheses in their
  conclusions. Proofs may choose a common infinite `λ`, then a regular `κ` sharply above it, using
  Mathlib `IsCardinalAccessibleCategory.uniformization_of_small` and `Cardinal.SharplyLT` together
  with accepted AL §1.1.2, §1.2.4, §2.1.4, §3.1.1, §5.2.1 and §5.2.2.
- **Held rows.** Do not use or duplicate AL §3.2.1 or §3.2.2. The pseudopullback here is the already
  formalized `CategoricalPullback`; no strict-pullback/isofibration result is needed.
- **Direction A.** `verify-accessible-limit-theorem`, branch `pr/accessible-limit-theorem`: direct
  uniformization and assembly of all accepted parametrized accessibility theorems.
- **Direction B.** `verify-accessible-limit-theorem-alt`, branch `al/accessible-limit-theorem`:
  independent common-`(κ, λ)` helper/finite-family formulation, then all public wrappers and
  consumers. Do not copy A or reduce the scope to a single construction.
- **Consumers.** Ordinary-import consumers for every construction family and every projection or
  forgetful functor; explicit identity-on-`Type` or comparable non-vacuity for all six algebra
  families, and meaningful inserter/equifier/pseudopullback consumers. Any deferral must be exact.
- **Checks.** Exact committed hashes and clean TauCeti-only diff; named builds; warning-fatal replay
  of every changed source; actual TauCetiTools `long_lines.py`; exact-base scoped lint; native
  LocalAxioms; ordinary-import public signatures/principal `#print axioms`; focused changed-module
  `isModule`; every declaration/proof at most 50 lines; new files below 1250 lines. No `sorry`, new
  axioms, `native_decide`, `set_option`, or meta code in `TauCeti/`. No full verifier, push, PR,
  issue or comment. Small builds require 15 GiB free and a 10 GiB floor.
- **Successor.** After this target, recompute every dependent waiting label, then take MC §3.2.3
  followed by MC §3.2.4. Keep reminder `r1470429` renewed and the bundle fresh for 08:00 UTC.
