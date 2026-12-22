# AccessibleLimits §1.2.4 Direction B — coordinator acceptance

Accepted `58b8ddd4e657f0b9491c0cc44c45193a3bef48bf` on `al/equifier-accessible`, based on
`f8605b63ba568fe5c8d610551187a17817eb8a5f`. The sole change is the new 217-line
`TauCeti/CategoryTheory/Presentable/EquifierAccessible.lean`, SHA-256
`a70c74a453bfbfd499db3e80b48be9dd65e5ed7ed27d6af9640e9db79a302466`.

## Statement and mathematical review

This is a genuinely independent dense-generator proof and does not import or use `cardinalInd`.
Selected §1.2.3 factorization shows that equifier stages are final in the canonical presentable
costructured-arrow category. The candidate restricts the dense colimit along that final inclusion,
reflects it to the equifier, and reindexes to a small model. It packages an essentially small
κ-filtered generator and proves accessibility. Presentability in the equifier implies ambient
presentability by mapping the generator's retract characterization into `K`; the converse follows
from full faithfulness and inclusion accessibility. Separate named instances prove general,
κ-filtered, and `lam`-chain inclusion preservation.

All three mandatory conclusions are therefore present with the exact standing hypotheses and only
`F` preserving κ-presentables. The suggested accessibility/presentability conjunction is a short
wrapper, while inclusion preservation is proved independently rather than omitted. The ordinary
consumer checks both presentability directions and identity-equifier non-vacuity.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 68 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,610-job** named
  build passed.
- The ordinary-import consumer checked accessibility, both presentability directions, both inclusion
  conclusions, and `equifier φ φ` non-vacuity.
- Nine principal axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
  Native LocalAxioms checked **26 declarations, zero violations**.
- Exact-base scoped lint passed source/header guards and **26 declarations with 13 environment
  linters**. The explicitly scoped one-module system check passed.
- The member's later combined scoped test failed only when its global module-system phase requested
  unrelated, unbuilt whole-library `.olean` files. That failure is retained and is not counted as a
  pass or as a candidate defect; the changed-module LocalAxioms, scoped lint and explicitly scoped
  module-system checks above are the valid evidence.
- One-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **100 columns**, and 16 declarations with maximum raw span **20** all passed.

This is selected local acceptance, not full verification or external CI. Direction A is selected for
integration because its 125-line canonical `cardinalInd` route is shorter; B remains an accepted
independent alternative and is not stacked with A. `smxz502v1` ended solved with both alternatives
accepted at 2026-12-22T20:54:14Z.
