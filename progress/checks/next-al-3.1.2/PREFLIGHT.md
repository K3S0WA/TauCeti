# AL §3.1.2 preflight — accessible iso-inserters

- **Target.** Under `(κ, λ)`, prove for the iso-inserter of `P, Q : H ⥤ G`, the category of pairs
  `(h, P h ≅ Q h)`, the same conclusions as AL §3.1.1: κ-accessibility, presentability detected by
  the underlying object, and preservation of κ-filtered colimits, λ-chain colimits and κ-presentable
  objects by the projection. (Pos, Rem. 5.2, pp. 18–19.)
- **Canonical source.** `canonical-excerpt.md`, fetched roadmap `origin/main`
  `6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4`.
- **Base.** `f60b3cef9889131e0b3317734347d3aeb5f7e9ca` on `programme`, including accepted
  AL §3.1.1 `2aa4be912da8e79330f092fb50e3ffad772cda75` in
  `TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean`.
- **Pins.** Lean 4.38.0-rc2; Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256, updated 2026-12-23T16:15:16Z, explicitly lists AL §3.1.2
  under “Next, in progress”. No new external claim or comment.
- **Collision check.** Current integration and pinned Mathlib searches found no `IsoInserter`
  implementation. A fresh web search found general Mathlib inserter-accessibility PRs but no direct
  Tau Ceti iso-inserter-accessibility collision; this is evidence, not a claim of exhaustiveness.
- **Explicit hold.** AL §3.2.1 and §3.2.2 are not part of this run. TauCeti#67569 is standard
  examples of isofibrations and TauCeti#67588 generalizes strict fibre products to strict pullbacks;
  do not duplicate them. No geometric-topology work.
- **Direction A.** `verify-iso-inserter-accessible`, branch `pr/iso-inserter-accessible`: construct
  the inverse-pair model and use accepted joint-equifier accessibility, with an explicit equivalence
  to the canonical iso-inserter and projection compatibility.
- **Direction B.** `verify-iso-inserter-accessible-alt`, branch `al/iso-inserter-accessible`: seek an
  independent universal-property/diagonal reduction to accepted pseudopullback/inserter APIs. Check
  the actual equivalence before using it; do not substitute `CategoricalPullback P Q` naively (it
  has two independent source objects), and do not merely duplicate A's inverse-pair construction.
- **Required.** Public introduction/elimination/projection APIs if the iso-inserter definition is
  new, all conclusions, a meaningful consumer and explicit non-vacuity or a precise deferral.
- **Checks.** Exact-base named builds, warning-fatal replays, actual long_lines.py, scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  external comment. Small builds need 15 GiB free and a 10 GiB floor; current free space is 61 GiB.
