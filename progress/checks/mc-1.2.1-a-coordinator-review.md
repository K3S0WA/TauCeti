# ModelCategories §1.2.1 Direction A — coordinator acceptance

Accepted repaired commit `e0b94bd11325302204ef2deaca850c199663d414` on
`pr/model-structure-independence`, based on `74ac7c0b6028f730c02c5a0bb15e23dcabb85ea6`.
The exact two-file, 348-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/ModelStructureIndependence.lean`, 180 lines, SHA-256
  `9deec7e5783a2b078b9c86e3cf58553bf6de6647eb130186228bbcd17adaeaa3`;
- `TauCeti/AlgebraicTopology/ModelCategory/ModelStructureIndependenceConsumer.lean`, 168 lines,
  SHA-256 `9f01929c75dde5933aed114ae5962c1055bebff4932fd80be05fa218ce0988d8`.

The only delta from the rejected commit is deletion of the four roadmap-citation lines. The earlier
and validation-track documentation rejections are preserved separately.

## Statement and mathematical review

The generic and model-specific transport results use only equality of weak-equivalence properties;
the localization and left-derived-pair propositions transport together, with no Brown, Quillen or
cofibration/fibration-equality premise added. `modelStructureLeftDerivedUnique` is obtained from
`Functor.leftDerivedUnique`; `modelStructureLeftDerivedUnique_hom_fac` states exactly
`whiskerLeft LC e.hom ≫ α' = α`, `modelStructureLeftDerivedUnique_unique` proves uniqueness via
`leftDerived_ext`, and `existsUnique_modelStructureLeftDerived` packages the existential-unique
statement. This is not a bare functor isomorphism.

`isIso_counits_of_isCofibrant_either` retains both arbitrary-`F` Brown hypotheses and both target
`W_E` classes, transports each derived pair to the other weak-equivalence presentation, and applies
Brown/Derives separately under each explicit model term. At any object satisfying the disjunction
of the two differently instantiated `IsCofibrant` predicates, it returns **both** `IsIso (α.app X)`
and `IsIso (α'.app X)`. No equality of cofibrations or fibrations is assumed.

## Independent checks

All checks used the exact repaired checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 52 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, warning-fatal core and candidate-consumer replays, and the
  **4,328-job** `--wfail` two-module build passed.
- The candidate's concrete canonical-derived-pair consumer on `CochainComplex.Plus (ModuleCat ℤ)`
  passed. Direction B's independent trivial-Type consumer, with a named model structure and actual
  canonical derived pairs, also compiled warning-fatally against this repaired core. Together they
  exercise transport, comparison/fac, uniqueness/`∃!`, and both counit-iso conclusions.
- All 13 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
  Native LocalAxioms checked **41 declarations across the two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **40 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and forbidden-construct scan all
  passed. Maximum raw declaration spans are **28** in the core, **15** in the candidate consumer
  and **43** in the independent Type consumer; widths are at most 100 columns.

The replay was described as background but ran foreground for about six minutes; all checks passed,
and MISTAKES.md entry 226 records that workflow error. Direction B's branch remains an unaccepted
validation alternative after its documentation rejection and budget exhaustion; only its consumer
was reused as additional downstream evidence, not as a second accepted solution.

This is local acceptance, not integration, full verification or external CI. No full verifier,
push, PR, issue, comment or publication is claimed. Accepted at 2026-12-23T03:42:05Z.
