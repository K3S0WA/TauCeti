# MC §2.4.1 preflight — left Quillen bifunctors

- **Definition.** A bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` between model categories is left Quillen when
  `F(∅,Y)` and `F(X,∅)` are initial for every `X,Y`, and `Functor.PushoutObjObj` of cofibrations is
  a cofibration, and a trivial cofibration whenever either input is trivial.
- **Consequences.** For cofibrant `X`, `F(X,−)` preserves cofibrations and trivial cofibrations;
  symmetrically in the other variable; and `F` satisfies the exact §1.3.1 hypothesis: for
  cofibrant `X,Y`, these fixed functors send trivial cofibrations between cofibrant objects into
  the target weak equivalences.
- **Canonical route.** For `∅ ⟶ X` and `j : K ⟶ L`, the pushout-product source is the pushout of
  `F(X,K)` along the map from initial `F(∅,K)` to `F(∅,L)`, which is also initial, so the corner is
  `F(X,j)`. Mathlib supplies `Functor.PushoutObjObj.ofIsInitialLeft/ofIsInitialRight`.
- **Base.** `c85f85405a3030f2d58446004a06e89ac7b2c0f2`, including accepted MC §1.3.1 and §2.1.1
  in `ModelCategory/TwoVariable.lean` and `ModelCategory/Quillen.lean`. Pins: Lean 4.38.0-rc2,
  Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists MC §2.4.1. Fresh web results emphasize the
  same initial-object condition; no local generic left-Quillen-bifunctor implementation was found.
- **Direction A.** `verify-quillen-bifunctor`, branch `pr/quillen-bifunctor`: direct class definition,
  initial-corner identification, fixed-variable Quillen proofs, and §1.3.1 derivability wrapper.
- **Direction B.** `verify-quillen-bifunctor-alt`, branch `al/quillen-bifunctor`: independent
  lifting-property/pushout-product and derived-two-variable assembly, not a duplicate of A's
  direct proof. It must also expose the full definition and both fixed-variable consequences.
- **Consumers.** Meaningful consumer and explicit non-vacuity or a precise deferral; do not hide a
  stronger adjunction-of-two-variables hypothesis in the main definition.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 51 GiB.
