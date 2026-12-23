# AccessibleLimits §3.1.1 Direction A — coordinator acceptance

Accepted `2aa4be912da8e79330f092fb50e3ffad772cda75` on `pr/categorical-pullback-accessible`,
based on `00c46af382e862281f8504af40f6ee375628790a`. The exact change is:

- new 741-line `TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean`,
  SHA-256 `7edc42957ae7b24c1c4dd4d6fec750b17c5a0b133c24e721fc00c5e67347e4de`;
- binary-product additions in `TauCeti/CategoryTheory/Presentable/Pi.lean`, full-file SHA-256
  `92fa04980f18d2c18a809529106b67109706a58809c22174a4659ccec0c1b25b`.

## Statement and mathematical review

The inverse-pair inserter into `B × B` yields quadruples `(a,c,θ',θ'')`. The Boolean joint equifier
imposes exactly `θ' ≫ θ'' = 𝟙` and `θ'' ≫ θ' = 𝟙`. `toCategoricalPullback` and
`ofCategoricalPullback` are genuine functors, and the equivalence supplies unit/counit inverse laws
and all projection compatibilities; there is no `eqToHom`/`HEq` repair or mere resemblance argument.

Joint §1.2.5 gives accessibility and ambient-detected presentability; ordinary inserter and binary
product facts give the exact componentwise presentability iff. `invFunIdAssoc` transports both
projection-colimit results through the equivalence, and the componentwise iff gives presentable
preservation. Both `F` and `G` preserve presentables. No pullback-accessibility premise or set-level
substitute appears, and the concrete consumer proves a `PUnit` triple is `ℵ₁`-presentable.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 58 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, both warning-fatal replays, and the **2,856-job** `--wfail`
  build passed.
- The ordinary-import consumer checked accessibility, both presentability directions, all six
  projection conclusions, the actual equivalence, and concrete non-vacuity.
- Nine principal axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
  Native LocalAxioms checked **164 declarations across the two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **164 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check`, and forbidden-construct scan all
  passed. Maximum raw declaration span is **35** in the target and **45** in `Pi.lean`, with maximum
  width **100** columns.

This is selected local acceptance, not full verification, integration, delivery selection or
external CI. Direction B remains active in `smxzdoppv`. No full verifier, push, PR, issue, comment,
or publication is claimed. Accepted at 2026-12-23T01:46:57Z.
