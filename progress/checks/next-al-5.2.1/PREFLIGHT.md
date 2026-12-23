# AL §5.2.1 preflight — accessible coalgebras

- **Target.** Under `(κ, λ)`, for an endofunctor `T` of `K`, prove the categories of coalgebras
  for `T`, for a copointed structure on `T`, and for a comonad structure on `T` are κ-accessible
  with colimits of λ-indexed chains; a coalgebra is κ-presentable exactly when its underlying
  object is; and the forgetful functor preserves κ-filtered colimits and λ-chain colimits.
- **Canonical route.** Inserter of `(𝟭, T)` by §2.1.4, followed by the joint equifier of §5.1.2
  by §1.2.5; the coassociativity source is again the forgetful functor.
- **Base.** `8782b72f1a1f16d9e2530f1e14201cc28317304f`, including accepted AL §1.2.5, §2.1.4,
  §5.1.2 and the newly integrated §4.1.1. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists AL §5.2.1. Fresh local/web searches found
  no implementation of the required cardinal-ranked three-category theorem.
- **Direction A.** `verify-coalgebra-accessible`, branch `pr/coalgebra-accessible`: canonical
  inserter/joint-equifier construction for all three categories with explicit equivalences and
  forgetful-functor compatibility.
- **Direction B.** `verify-coalgebra-accessible-alt`, branch `al/coalgebra-accessible`: a packed
  ordinary-equifier or genuinely different Eilenberg–Moore accessibility construction, not a
  duplicate of A. It must also prove exact underlying-object presentability and both forgetful
  colimit-preservation conclusions.
- **External hold.** The narrative Section Dependencies mention AL §3.2.1, held for TauCeti#67569.
  Do not duplicate that isofibration work or AL §5.1.3. If a required result from #67569 is actually
  needed, stop and record the dependency rather than reproving it. No geometric topology.
- **Consumers.** Meaningful forgetful-functor consumer and explicit non-vacuity (for example an
  identity endofunctor/comonad), or a precise deferral.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 56 GiB.
