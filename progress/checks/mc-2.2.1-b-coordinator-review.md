# ModelCategories §2.2.1 Direction B — coordinator acceptance

Accepted `0937047fd77ffff203e818bd0140fd0823f1a072` on `al/quillen-equivalence`, based on
`a28995accc9896c22d3b393ed2c8bed1aa355ca7`. The exact two-file, 704-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalence.lean`, 554 lines, SHA-256
  `ad4e81845425aa92dca28f5c39c33a598c2bdaeb7d879ab28847c2c6fbdee27d`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceConsumer.lean`, 150 lines, SHA-256
  `60d41f294578833e54cff2ad9f40645b5959a2b104cbd7b4223aaf150d3244e8`.

## Statement and mathematical review

The named localizer has underlying `CofibrantObject.ι ⋙ F`, with a public isomorphism and no
arbitrary weak-equivalence preservation premise. `localizedFunctorIsoTotalLeftDerived` is obtained
by `leftDerivedUnique` and exposes counit compatibility, not a definitional-coincidence claim.

The public class and characterization theorems cover all four required forms:

- the defining `IsLocalizedEquivalence` of the restricted localizer;
- both derived-left and derived-right equivalences, hence the derived adjoint equivalence;
- the exact direct `WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f)` for cofibrant `X`
  and fibrant `Y`;
- derived unit/counit isomorphisms at those objects, and Hovey's named replacement composites.

The proofs use derived compatibility equations, saturation/reflection and cofibrant/fibrant
resolution without properness, accessibility or stronger premises. The identity consumer applies
every characterization and the comparison equation, using actual canonical derived data.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 41 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,468-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- All 17 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **78 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **77 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan all passed. Declaration spans are at most 50 and widths at most 98.
- The replay ran foreground for about four minutes after a background promise; MISTAKES.md entry
  238 records that workflow error. Two earlier record-edit blank-line findings are entry 237.

This is local acceptance as a complete solution, not integration, full verification or external
CI. Direction A remains active for its alternative proof. No full verifier, push, PR, issue,
comment or publication is claimed. Accepted at 2026-12-23T07:37:32Z.
