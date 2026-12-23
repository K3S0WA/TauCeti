# AL §4.1.1 preflight — accessible functor categories

- **Target.** Under `(κ, λ)`, for a κ-small category `C` and κ-accessible `K` with colimits of
  λ-indexed chains, prove `C ⥤ K` is κ-accessible and a functor is κ-presentable exactly when all
  its values are. (Pos, Thm 6.1, p. 19.)
- **Canonical route.** Joint inserter of “source” and “target” from the product over objects to the
  product over arrows, then joint equifiers over composable pairs and objects. Preserve the exact
  pointwise-presentability conclusion and κ-smallness of `C`.
- **Base.** `bfde00d2363d4ca03539843d9a6e4eb22b08c867`, including accepted AL §1.1.3, §1.2.5,
  §2.1.5 and the newly integrated AL §3.1.2. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists AL §4.1.1 under “Next, in progress”. No
  external comment or new Intention. Fresh search found no direct Tau Ceti collision; local search
  found no general pointwise functor-category theorem already closing the target.
- **Direction A.** `verify-functor-category-accessible`, branch `pr/functor-category-accessible`:
  implement the canonical source/target joint-inserter model and the composition/identity joint
  equifiers, with an explicit equivalence to `C ⥤ K` and evaluation compatibility.
- **Direction B.** `verify-functor-category-accessible-alt`, branch
  `al/functor-category-accessible`: independent packed/final-presentation or limit-sketch assembly
  using accepted accessibility infrastructure, not a duplicate of A's two-equifier construction.
  It must also prove exact pointwise presentability and evaluation compatibility, not merely an
  accessibility existential.
- **Consumers.** Include a meaningful evaluation/discrete-diagram consumer and explicit non-vacuity
  or a precise deferral; do not claim the stronger chain-free Arrow theorem from this proof.
- **Holds.** Do not work on AL §3.2.1/§3.2.2 (TauCeti#67569/#67588) or geometric topology.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 58 GiB.
