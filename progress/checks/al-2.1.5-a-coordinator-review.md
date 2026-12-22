# AccessibleLimits §2.1.5 Direction A — coordinator acceptance

Accepted `90dc2a77cf223bde0ccb3c5d226b53178d654596` on `pr/joint-inserter-accessible`, based on
`075df55091dc7e8f2ccfb2076778d5392a56e17e`. The sole change is the new 214-line
`TauCeti/CategoryTheory/Inserter/JointAccessibleLimits.lean`, SHA-256
`95bcbbc6447c6625d0460b214070b2a8f98f7c4e32ad1a3625e062f66f79bfee`.

## Statement and mathematical review

`jointInserter F G` is exposed as the canonical abbreviation `Inserter (Functor.pi' F)
(Functor.pi' G)`. Public declarations cover object construction, componentwise structure maps,
object eta, morphism construction, underlying-map computation, and the componentwise inserter
square. This is the intended joint object/morphism API, not an anonymous use of the packed category.

The arbitrary `HasCardinalLT ι κ` family and componentwise standing hypotheses are intact, with only
each `F i` preserving κ-presentable objects. Product accessibility, packed accessibility, chain
colimits, and packed presentability feed ordinary §2.1.4 to prove all five conclusions: κ-accessible
joint inserter, exact presentability iff, both projection-colimit results, conservativity, and
preservation/reflection of presentables. No finite-index, target-presentability, or
joint-accessibility premise is added.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 60 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,628-job**
  `--wfail` build passed.
- The arbitrary-family ordinary consumer checked accessibility, both presentability directions,
  both projection-colimit results, conservativity, preservation/reflection, and Unit identity
  non-vacuity.
- All 16 principal axiom reports stay within the allowed list. Native LocalAxioms checked **17
  declarations, zero violations**.
- Exact-base scoped lint passed source/header guards and **17 declarations with 13 environment
  linters**. The explicitly scoped one-module system check passed.
- One-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **98 columns**, and 16 declarations with maximum raw span **22** all passed.

This is selected local acceptance, not full verification, integration, delivery selection or
external CI. Direction B remains active in `smxzbxrv4`. No full verifier, push, PR, issue, comment,
or publication is claimed. Accepted at 2026-12-22T23:57:57Z.
