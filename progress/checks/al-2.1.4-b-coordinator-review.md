# AccessibleLimits §2.1.4 Direction B — coordinator acceptance

Accepted `1d4dd0f297eafbf47ab1bc16180338e82f489d7d` on `al/inserter-accessible`, based on
`6bb7ce107daec1e52629b6b1b10b513add60241b`. The sole change is the new 302-line
`TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean`, SHA-256
`475cdbb935e5e62e56ae8813c4d8a997f3f9b3c2759806431353a074c57c9a69`.

## Statement and mathematical review

The candidate identifies the whole inserter with `cardinalInd` of its presentable-underlying objects
using accepted finality and the reflected dense presentation. It avoids the tempting circular
`isCardinalAccessibleCategory_cardinalInd` shortcut, which would assume accessibility of the ambient
inserter. Instead it uses `isCardinalFilteredGenerator_inverseImage_ι`, rewrites the `cardinalInd`
property to `⊤`, and transports through `topEquivalence`. Smallness is proved with shrunk
structure-map hom types and transport along underlying isomorphisms.

The forward presentability direction maps the `cardinalInd` retract characterization through the
projection; public §2.1.1 gives the reverse. Separate declarations prove both projection-colimit
instances, `ReflectsIsomorphisms` conservativity, and preservation/reflection of κ-presentables.
Only `F` preserves presentables and no `κ = ℵ₀` specialization occurs. Removing the unused separate
chain-colimit premise on `L` strengthens the result; all remaining standing hypotheses are retained.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 63 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,780-job**
  `--wfail` build passed.
- The ordinary-import consumer checked all five conclusions and uncountable
  `Type`/identity/`PUnit` non-vacuity.
- Nine principal axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
  Native LocalAxioms checked **15 declarations, zero violations**.
- Exact-base scoped lint passed source/header guards and **14 declarations with 13 environment
  linters**. The explicitly scoped one-module system check passed.
- One-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **93 columns**, and 12 declarations with maximum raw span **39** all passed.

This is selected local acceptance, not full verification or external CI. Direction A is selected for
integration because its 225-line direct dense presentation is shorter; B remains an accepted
independent alternative and is not stacked with A. `smxz912ch` ended solved with both alternatives
accepted at 2026-12-22T23:17:48Z.
