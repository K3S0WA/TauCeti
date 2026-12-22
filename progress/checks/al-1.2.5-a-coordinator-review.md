# AccessibleLimits §1.2.5 Direction A — coordinator acceptance

Accepted `433f7c1b7c5ed4380c973afe2aab994ccd8d7ddc` on `pr/joint-equifier-accessible`, based on
`6da77fdf97384897616e6454a0b798707bab1f26`. The exact two-file change is:

- new `TauCeti/CategoryTheory/Presentable/JointEquifierAccessible.lean`, 134 lines, SHA-256
  `ab176af7087d5b687095c8415d11d718d4f69061b7f1b0e4ce2020edb5dc53da`;
- 34 added lines in canonical `TauCeti/CategoryTheory/Presentable/Pi.lean`, full-file SHA-256
  `80a0822a93b8052717404a0de87385eeb1b1839cf62c41dc0293c3ed9bdbf08e`.

## Statement and mathematical review

The arbitrary `HasCardinalLT ι κ` family and componentwise standing hypotheses are intact, with only
each `F i` preserving κ-presentable objects. `jointEquifier_eq_equifier_pi'` identifies the joint
property with the ordinary equifier of `NatTrans.pi'` data by function extensionality and component
evaluation. Ordinary §1.2.4 then supplies accessibility, both directions of the exact presentability
iff, and both inclusion instances.

The new generic helpers are correctly placed in `Pi.lean`: componentwise preservation assembles
cocones with `Pi.isColimitCoconeOfComponents`; packed accessibility applies that at every κ-filtered
shape; packed presentability uses the κ-small product presentability theorem. No finite-index or
target-functor presentability premise is added. The ordinary-import consumer covers an arbitrary
family and Unit identity non-vacuity rather than proving only the Unit case.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 65 GiB free before the replay.

- Actual TauCetiTools `long_lines.py` passed on both modules and the consumer.
- Both copied modules passed warning-fatal elaboration; the **2,800-job** named build passed.
- The arbitrary-family consumer checked accessibility, both presentability directions, both
  inclusion-preservation results, and Unit identity non-vacuity.
- Native LocalAxioms checked **50 declarations across the two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **50 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check`, and forbidden-construct scan all
  passed. Maximum width is 100 columns. New declaration spans are at most **27** in the joint module
  and **34** in the product helpers.

This is selected local acceptance, not full verification, integration, delivery selection or
external CI. Direction B remains active on its scoped-lint repair. No full verifier, push, PR,
issue, comment, or publication is claimed. Accepted at 2026-12-22T21:39:59Z.
