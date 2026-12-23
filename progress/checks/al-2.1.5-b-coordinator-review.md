# AccessibleLimits §2.1.5 Direction B — coordinator acceptance

Accepted `929d51beef499c0a1a8b169b12a0ea733beb286f` on `al/joint-inserter-accessible`, based on
`075df55091dc7e8f2ccfb2076778d5392a56e17e`. The sole change is the new 278-line
`TauCeti/CategoryTheory/Inserter/JointAccessibleLimits.lean`, SHA-256
`9e6068d0a67c6f577bd7e67a82cfce1a8ec7821787bf6622e9441fa562b647c7`.

## Statement and mathematical review

The public `jointInserter` abbreviation, packed projection, object constructors/projections, and
componentwise morphism introduction/elimination correctly expose the joint category. Arbitrary
`HasCardinalLT ι κ` and only source-functor presentability are preserved.

Packed §2.1.3 finality and the reflected dense presentation identify `⊤` with the
presentable-underlying `cardinalInd`. Accessibility then uses the generic inverse-image generator and
`topEquivalence`, not ordinary §2.1.4 accessibility or the circular `cardinalInd` accessibility
shortcut. Forward presentability uses the `cardinalInd` retract characterization; ordinary packed
inserter presentability gives the reverse. Projection-colimit instances, conservativity, and
preservation/reflection are separately proved. The ordinary-import consumer covers every conclusion
and Unit/identity/PUnit non-vacuity.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 60 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,808-job**
  `--wfail` build passed.
- The arbitrary-family consumer checked all five conclusions and Unit/identity/PUnit non-vacuity.
- Thirteen principal axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
  Native LocalAxioms checked **19 declarations, zero violations**.
- Exact-base scoped lint passed source/header guards and **19 declarations with 13 environment
  linters**. The explicitly scoped one-module system check passed.
- One-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **96 columns**, and 18 declarations with maximum raw span **44** all passed.

This is selected local acceptance, not full verification or external CI. Direction A is selected for
integration because its 214-line pure product specialization is shorter; B remains an accepted
independent alternative and is not stacked with A. `smxzbxrv4` ended solved with both alternatives
accepted at 2026-12-23T00:04:41Z.
