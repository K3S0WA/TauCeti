# ModelCategories §5.1.1: right-induced structure

## Result and location

Direction A is implemented on branch `pr/induced-model` in
`/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cat-presentability`.
The clean head is `c21ae7f15f234c33e4b31b05e41e31c5b0a590ab`, one commit after the required base
`8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a`.

Changed files, relative to that worktree:

- `TauCeti/AlgebraicTopology/ModelCategory/Induced.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/InducedConsumer.lean`

The main declaration is `HomotopicalAlgebra.exists_rightInduced_iff`. For a model category `M`,
a right adjoint `U : C ⥤ M`, finite limits and colimits on `C`, and the two exact
`HasFactorization` premises for the right-lifted pairs, it gives an iff between

`((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U`

and existence of `MC : ModelCategory C` with all five equalities

- weak equivalences: `(weakEquivalences M).inverseImage U`;
- fibrations: `(fibrations M).inverseImage U`;
- cofibrations: `((trivialFibrations M).inverseImage U).llp`;
- trivial cofibrations: `((fibrations M).inverseImage U).llp`;
- trivial fibrations: `(trivialFibrations M).inverseImage U`.

There are no local-presentability or accessibility hypotheses or conclusions.

## Mathematical proof

Write `A = (trivialFibrations M).inverseImage U`,
`B = (fibrations M).inverseImage U`, and
`W = (weakEquivalences M).inverseImage U`. The candidate classes are cofibrations `A.llp`,
fibrations `B`, and weak equivalences `W`.

First, `A = B ⊓ W`, by `trivialFibrations` and `inverseImage_inf`. The two supplied
right-lifted factorization systems therefore have pairs `(A.llp, A)` and `(B.llp, B)`.
The substantive step is the equality `A.llp ⊓ W = B.llp`.

For the reverse inclusion, `A ≤ B` because a trivial fibration is a fibration. Antitonicity of
`llp` gives `B.llp ≤ A.llp`, while the assumed acyclicity criterion gives `B.llp ≤ W`.

For the forward inclusion, take `f : A.llp ⊓ W` and factor it as `f = i ≫ p` with `i : B.llp`
and `p : B`. Acyclicity makes `i` weak. Since `f` is weak, inverse-image two-out-of-three makes
`p` weak. Thus `p : A`, so the cofibration `f : A.llp` lifts against `p`. The lifting square
presents `f` as a retract of `i`, and `B.llp` is closed under retracts; hence `f : B.llp`.
This is `rightInduced_trivialCofibrations_eq` in the source.

Consequently the candidate trivial cofibrations are exactly `B.llp`. The two required WFSs are
then the supplied right-lifted WFSs, and `ModelCategory.mk'` constructs
`ModelCategory.rightInduced U h`.

Conversely, any model structure with the stated actual trivial-cofibration equality satisfies
`B.llp = trivialCofibrations C ≤ weakEquivalences C = W`. This is the necessity direction of the
iff; it does not infer the criterion from an unnamed or merely analogous structure.

## Ordinary-import consumer

`InducedConsumer.lean` applies both directions of the iff to the full five-class existential.
It also installs the public nonempty empty-generator model structure on `Type w`, uses the
identity right adjoint, derives both factorization premises from CM5 and the lifting identities,
proves the acyclicity premise, constructs the induced model category, and projects its weak
equivalence and trivial-cofibration equalities.

## Verification evidence

All commands used the required wrapper for Lean/Lake:

- Named build:
  `tauceti.py --repo WORKTREE lake build --wfail TauCeti.AlgebraicTopology.ModelCategory.Induced TauCeti.AlgebraicTopology.ModelCategory.InducedConsumer`
  passed (2750 jobs). Log: `checks/named-build.log`.
- Source replay of each changed file with
  `lake env lean -DwarningAsError=true FILE` passed. Logs:
  `checks/core-warning-fatal.log` (empty) and `checks/consumer-warning-fatal.log`.
- Seven ordinary-import principal axiom reports contain only `propext`, `Classical.choice`, and
  `Quot.sound`; no forbidden axiom names occur.
- Native `LocalAxioms`: 2 modules, 19 declarations, 0 violations. Log:
  `checks/native-axioms.log`.
- Exact-base scoped lint:
  `tauceti.py --repo WORKTREE lake lint -- --base 8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a`
  passed: 2 modules, 19 declarations, 13 environment linters, no source findings. Its generated
  lint tool emitted only pre-existing Batteries deprecation warnings. Log: `checks/scoped-lint.log`.
- Actual `long_lines.py`, forbidden-construct scan, and `git diff --check` passed. Both files have
  at most 100 columns and are below 1250 lines.
- `df` was checked before every build/replay. It began with at least 15 GiB available and ended
  above 10 GiB; see `checks/df-*.log` and `checks/final-state.log`.

The full default verifier, whole-library build, and downstream importer suite were not run; the
requested named builds and exact-base scoped checks were run instead. No push, PR, issue,
comment, submission branch, programme edit, or finished `pr/sub-*` ref change was made. No
§5.1.2 or accessibility result is claimed.
