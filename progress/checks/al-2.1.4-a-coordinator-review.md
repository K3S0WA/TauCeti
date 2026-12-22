# AccessibleLimits §2.1.4 Direction A — coordinator acceptance

Accepted `ce288ae6b13dffe001a5bc5dfdc10da3b1c01b7a` on `pr/inserter-accessible`, based on
`6bb7ce107daec1e52629b6b1b10b513add60241b`. The sole change is the new 225-line
`TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean`, SHA-256
`cec66a20916ef7a9081fa011906eb61589746bf75917288fe0c38f9b6fd54128`.

## Statement and mathematical review

The direct final restricted dense presentation reindexes the canonical underlying colimit along the
accepted §2.1.3 final projection, reflects it to the inserter, and packages an essentially small
κ-filtered generator. Smallness of inserters over a small property is proved using the sigma type of
an underlying object and structure map; essential smallness transports structure maps along
underlying isomorphisms. No `cardinalInd` route or new pentagon proof is used.

The generator and public §2.1.1 give the exact `IsCardinalPresentable X κ ↔
IsCardinalPresentable X.obj κ`. Separate public declarations prove projection preservation of
κ-filtered and `lam`-chain colimits, `ReflectsIsomorphisms` conservativity, and
preservation/reflection of κ-presentables. Only `F` preserves presentables, and there is no
`κ = ℵ₀` specialization or inserter-accessibility premise. The retained chain hypothesis on `L` is
explicitly documented as a standing roadmap premise unused by this direct argument.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 63 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,598-job**
  `--wfail` build passed.
- The ordinary-import consumer checked the exact suggested conjunction, every README-only
  conclusion, and uncountable `Type 0`/`PUnit` non-vacuity.
- Eleven principal axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
  Native LocalAxioms checked **16 declarations, zero violations**.
- Exact-base scoped lint passed source/header guards and **16 declarations with 13 environment
  linters**. The explicitly scoped one-module system check passed.
- One-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **95 columns**, and 15 declarations with maximum raw span **32** all passed.

This is selected local acceptance, not full verification, integration, delivery selection or
external CI. Direction B remains active in `smxz912ch`. No full verifier, push, PR, issue, comment,
or publication is claimed. Accepted at 2026-12-22T23:07:30Z.
