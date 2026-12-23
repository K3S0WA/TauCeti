# MC §3.2.2 preflight — homotopy cocartesian and cartesian squares

- **Target.** Define when a commutative square is homotopy cocartesian: it exhibits its terminal
  corner as a homotopy colimit of the span formed by the other three corners. Define homotopy
  cartesian dually. (Cisinski, Def. 2.3.22.)
- **Scope.** This is a definition target, not the later theorem that pushout squares with
  cofibrations between cofibrant objects are homotopy cocartesian, nor the later isomorphic-
  pushout characterization. Use the actual span cocone/cone and accepted §3.1.1 universal property.
- **Base.** `49ab60578ab2e21d1b38417077876ea8d0ddf1a7`, including accepted MC §3.1.1, §3.1.4 and
  §3.1.5, and the projective span model structure of §3.2.1. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists MC §3.2.2. No geometric topology or
  unrelated target.
- **Direction A.** `verify-homotopy-cocartesian`, branch `pr/homotopy-cocartesian`: direct
  homotopy-colimit definition and opposite-category dual, with public introduction/elimination
  APIs and meaningful witnesses.
- **Direction B.** `verify-homotopy-cocartesian-alt`, branch `al/homotopy-cocartesian`:
  independent universal-property/duality formulation, checking the exact span and terminal
  corner rather than assuming a pushout or pullback already exists.
- **Consumers.** Meaningful identity-square/dual consumer and explicit non-vacuity or a precise
  deferral; do not prove the later pushout theorem as a definition.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 44 GiB.
