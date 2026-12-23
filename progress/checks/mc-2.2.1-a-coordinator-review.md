# ModelCategories §2.2.1 Direction A — coordinator acceptance

Accepted `8518031aac1d7052666a0860fd387235f16d1366` on `pr/quillen-equivalence`, based on
`a28995accc9896c22d3b393ed2c8bed1aa355ca7`. The exact two-file, 617-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalence.lean`, 492 lines, SHA-256
  `4e97a9d96fe7de14cc8b11d7e15ce4ed8864330ec41cb63fb5e955e2ce236ff4`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceConsumer.lean`, 125 lines, SHA-256
  `002cf55176b1b535b9265d73f4416e90f0e6ea30084405281391ebbf7cee9100`.

## Statement and mathematical review

The named restricted localizer is `CofibrantObject.ι ⋙ F`, with a public commutation isomorphism.
`localizedFunctorIsoTotalLeftDerived` is obtained by `leftDerivedUnique` after constructing the two
derived counits, not by a definitional-coincidence argument. It transports the defining localized
equivalence to total-left-derived equivalence and to both derived-left/right equivalences.
`derivedEquivalence` is an actual `HC ≌ HD` with functor and inverse equations.

The remaining theorems prove the restricted derived unit/counit characterization, the exact direct
`WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f)`, and Hovey's replacement composites.
The arguments use derived compatibility, saturation, cancellation and resolution without extra
properness, functorial-resolution or accessibility premises. The identity consumer proves the
definition by the direct criterion and applies every other formulation, including initial/terminal
unit/counit/direct witnesses.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 41 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,470-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- An independent statement audit covered the named localizer, both derived equivalences, derived
  unit/counit conditions, exact direct adjunct criterion and replacement conditions.
- All 22 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **60 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **60 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan all passed. The longest declaration is 48 lines and widths are at most
  100 columns.
- The first added statement audit put `X` in the wrong category, and a subsequent final-log
  variable mistake was another harness-only error. Both were corrected without changing candidate
  source; MISTAKES.md entries 239–240 record them and the foreground continuation.

This is local acceptance as a second complete solution, not integration, full verification or
external CI. Direction A is selected for integration because its 617-line proof is shorter than
B's 704-line alternative and exposes an explicit derived adjoint equivalence. The alternatives are
not stacked. No full verifier, push, PR, issue, comment or publication is claimed. Accepted at
2026-12-23T07:52:33Z.
