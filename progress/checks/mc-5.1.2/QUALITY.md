# MC 5.1.2 quality and statement audit

## Commit and scope

- Head: `074ca4f3348c5b9b68238b868109830d94e4485d`; parent/base:
  `fe09e95b0e6614f277850b7e4b8793f1facc74e0`.
- Only `TauCeti/AlgebraicTopology/ModelCategory/AccessibleInduced.lean` changed: +199/-0.
  Consequently the MC 5.1.1 five-class criteria in `Induced.lean` and `LeftInduced.lean` are
  unchanged.
- The two roadmap statements retain the exact existential accessibility conjunct, the exact
  weak-equivalence and fibration/cofibration equations, and the stated acyclicity right sides.
- Forward witnesses are the named `ModelCategory.rightInduced` and `leftInduced` constructors.
  Their accessibility is packaged by `IsAccessibleModel.of_isAccessibleWFS`, using respectively
  `isAccessibleWFS_rightLifted` and `isAccessibleWFS_leftLifted`.
- Reverse directions rewrite with the two class equations and `fibrations_llp` or
  `cofibrations_rlp`, then use `trivialCofibrations_sub_weakEquivalences` or
  `trivialFibrations_sub_weakEquivalences`.
- The `Type 0` statements pin the source classes to explicit `MC0`/`MK0`; this prevents an
  existential model-structure binder from being selected as the source instance.

## Quality pass

- Q1 Mathlib duplicates: checked — exact-name and related-statement searches in the pinned
  Mathlib for accessible right/left-induced structures, inverse-image class equations, and the
  six new declaration names found no duplicate. The proofs use the existing induced
  constructors, induced-class lemmas, WFS lifting theorems, and accessibility constructor rather
  than reproving them.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the exact base contains none of the
  six names or the corresponding accessible-induced statement. Live lexical GitHub issue-search
  API queries restricted to open TauCeti PRs were run separately for all six names on
  2026-12-28; each returned `total_count=0` and `incomplete_results=false`. See
  `open-pr-search.md`. This is an exact-token check, not a semantic search of every PR diff.
- Q3 Hypotheses: declined — the per-declaration dispositions below cover every hypothesis and
  instance. There are no private or global helper declarations. “Formation” is used only where
  the inspected statement or named constructor cannot be elaborated without the argument.
  - Shared accessibility minimality, declined: for identity `U`/`V`, the fixed two classes
    determine the other model classes through lifting, while acyclicity follows from the model
    axioms. Thus a counterexample dropping `IsAccessibleModel` would be a locally presentable
    but non-accessible model category. No such example was checked here, so necessity is not
    claimed. This applies to both main equivalences and both `Type 0` consumers; for the two
    named-accessibility helpers it is the same unresolved minimality question.
  - Shared target local presentability, declined: any left-side witness itself implies local
    presentability of `C`/`K`. A counterexample therefore needs a non-locally-presentable `C`/`K`
    for which the displayed adjunction and acyclicity still hold. No concrete example satisfying
    all the other hypotheses was checked. The WFS lifting results consume this exact instance,
    but that proof use is not presented as a counterexample.
  - Shared adjoint minimality, declined: no non-adjoint counterexample satisfying the other
    hypotheses was checked. The reverse construction and both accessible WFS lifting theorems
    genuinely consume the right/left-adjoint instance, but the roadmap equivalence itself is not
    falsely advertised as requiring it on that basis alone.
  - `ModelCategory.isAccessibleModel_rightInduced`: `[Category M]` and `[Category C]` are checked
    formation data for the morphism properties and `U`; `[ModelCategory M]` is checked formation
    data for all four displayed source classes. The two `HasFactorization` instances and `h` are
    checked arguments required by the inspected signature of `rightInduced U h` in the conclusion.
    `IsAccessibleModel`, `IsLocallyPresentable`, and `U.IsRightAdjoint` use the shared declined
    dispositions above.
  - `ModelCategory.isAccessibleModel_leftInduced`: `[Category M]` and `[Category K]` are checked
    formation data; `[ModelCategory M]` supplies the displayed classes. Both `HasFactorization`
    instances and `h` are checked arguments required by `leftInduced V h` in the conclusion.
    `IsAccessibleModel`, `IsLocallyPresentable`, and `V.IsLeftAdjoint` use the shared declined
    dispositions above.
  - `exists_accessible_rightInduced_iff`: the two category instances and `[ModelCategory M]` are
    checked formation data for the exact statement. `IsAccessibleModel`, local presentability of
    `C`, and `U.IsRightAdjoint` use their respective shared declined dispositions. No hidden
    factorization hypothesis occurs; both are constructed locally from accessible WFS lifting.
  - `exists_accessible_leftInduced_iff`: the two category instances and `[ModelCategory M]` are
    checked formation data. `IsAccessibleModel`, local presentability of `K`, and
    `V.IsLeftAdjoint` use their respective shared declined dispositions. No hidden factorization
    hypothesis occurs.
  - `exists_accessible_rightInduced_type_zero`: `MC0` is checked formation data for the explicit
    source weak-equivalence and fibration classes on the right side. `hA` uses the shared
    accessibility declined disposition. There are no additional instance hypotheses.
  - `exists_accessible_leftInduced_type_zero`: `MK0` is checked formation data for the explicit
    source weak-equivalence and cofibration classes. `hA` uses the shared accessibility declined
    disposition. There are no additional instance hypotheses.
- Q4 Section variables: checked — `M`, its category/model-category instances, and every universe
  occur in the statements; no `omit` or hidden auxiliary section hypothesis is used. The final
  pre-commit warning-fatal build reported no unused-variable or concrete-instance warning.
  Explicit `MC0`/`MK0` arguments avoid the concrete-instance linter and, importantly, avoid
  capture by the existential structure. The class-conclusion helpers are theorems rather than
  global instances because a category can carry several model structures and `h` is explicit.
- Q5 Proofs of at most 50 lines: checked for the committed source — its six declaration spans
  have maximum 30 after the final edits. The file has 199 lines and no line exceeds 100
  characters. The independent consumer replay/span step was not reached because of the disk
  stop; no passing result for it is claimed.

## Verification limitation

The final source built successfully with `--wfail` before the commit (`logs/build-05.log`, 3156
jobs), and the commit contains that identical source. The required exact-clean-head audit then
stopped at its first disk gate: 15,640,900 KiB available versus 15,728,640 KiB required. No
cleanup or retry was performed. Therefore the post-commit replay, consumers, axiom reports,
native LocalAxioms, focused module-system check, and exact-base lint are not claimed as run.
