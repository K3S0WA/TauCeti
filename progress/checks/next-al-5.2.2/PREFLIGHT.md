# AL §5.2.2 preflight — accessible algebras

- **Target.** Under `(κ, λ)`, with an endofunctor `T` that moreover preserves κ-presentable objects,
  prove the categories of algebras for `T`, for a pointed structure on `T`, and for a monad
  structure on `T` are κ-accessible with colimits of λ-indexed chains; an algebra is κ-presentable
  exactly when its underlying object is; and the forgetful functor preserves κ-filtered colimits
  and λ-chain colimits.
- **Canonical route.** Inserter of `(T, 𝟭)`, followed by the joint equifier whose sources are the
  forgetful functor `U` for the unit law and `U ⋙ T ⋙ T` for associativity. Both preserve
  κ-presentable objects by §2.1.4 and the explicit hypothesis on `T`.
- **Base.** `a349025b38e306981174944c4ab3f80653a5665f`, including accepted AL §1.2.5, §2.1.4,
  §5.1.2 and the newly integrated §5.2.1. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists AL §5.2.2. Local searches found no existing
  cardinal-ranked three-category algebra implementation.
- **Direction A.** `verify-algebra-accessible`, branch `pr/algebra-accessible`: canonical
  inserter/joint-equifier construction for all three categories with explicit equivalences and
  forgetful compatibility.
- **Direction B.** `verify-algebra-accessible-alt`, branch `al/algebra-accessible`: a packed
  ordinary-equifier or genuinely different Eilenberg–Moore construction, not a duplicate of A.
  It must prove the same underlying-object presentability and both forgetful-colimit conclusions.
- **External hold.** Do not duplicate AL §3.2.1/§5.1.3 isofibration work held for TauCeti#67569.
  If that missing result becomes necessary, stop and record the dependency. No geometric topology.
- **Consumers.** Meaningful forgetful-functor consumer and explicit non-vacuity, for example an
  identity endofunctor/monad, or a precise deferral.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 53 GiB.
