# Left-induced model structures: completion report

## Commit and scope

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-accessibility-completeness-r3`
- Branch: `al/induced-model`
- Base: `8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a`
- Head: `3e2ae66a1fc8cb4c254f337795ed9c6ce5366d4c`
- The worktree is clean and exactly two source files changed, with 454 insertions:
  - `TauCeti/AlgebraicTopology/ModelCategory/LeftInduced.lean` (222 lines), SHA256
    `b06d46ca1089a7aa6baf52b4f6a73089f802fe3ee786f5e285edcb84a5ffbac2`.
  - `TauCeti/AlgebraicTopology/ModelCategory/LeftInducedConsumer.lean` (232 lines), SHA256
    `a953c4300e820ffb43907516c70582c1982e7b1b91eaa4c57fb12dabd9dc4fcd`.

No other ref was changed. There was no push, PR, issue, comment, submission branch, programme edit,
or §5.1.2/accessibility claim.

## Mathematical declarations

For a model category `M`, a left adjoint `V : K ⥤ M`, finite limits and colimits on `K`, and the
exact two `HasFactorization` premises for
`(cofibrations M).inverseImage V` with its `rlp` and
`(trivialCofibrations M).inverseImage V` with its `rlp`, the file defines
`HomotopicalAlgebra.ModelCategory.leftInduced` using `ModelCategory.mk'`.

The five public class lemmas identify, respectively, weak equivalences with
`(weakEquivalences M).inverseImage V`, cofibrations with `(cofibrations M).inverseImage V`,
fibrations with `((trivialCofibrations M).inverseImage V).rlp`, trivial cofibrations with
`(trivialCofibrations M).inverseImage V`, and trivial fibrations with
`((cofibrations M).inverseImage V).rlp`.

`HomotopicalAlgebra.exists_leftInduced_iff` states that existence of a model category with exactly
those five classes is equivalent to
`((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V`.
Sufficiency proves the two intersection equalities by the factorization/retract argument and uses
inverse-image two-out-of-three. Necessity rewrites by the actual induced trivial-fibration equality.
The reverse inclusion uses antitonicity of `rlp` and `trivialCofibrations_sub_cofibrations`.

The ordinary-import consumer applies both directions of the iff to the identity on `Type w`. Its
model structure has isomorphisms as weak equivalences and all maps as cofibrations and fibrations;
`boolUnit_not_weakEquivalence` supplies a non-bijective witness.

## Verification

Every Lean/Lake invocation used the required wrapper. Let
`WRAP=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.skill/tauceti-contribute/scripts/tauceti.py`
and `WT` be the worktree above.

- `python3 "$WRAP" --repo "$WT" lake build --wfail
  TauCeti.AlgebraicTopology.ModelCategory.LeftInduced
  TauCeti.AlgebraicTopology.ModelCategory.LeftInducedConsumer`
  passed on the committed head: 1850 jobs. See `checks/named-build.log`.
- `python3 "$WRAP" --repo "$WT" lake env lean -DwarningAsError=true` on each changed source passed;
  both logs are empty. See `checks/core-warning-fatal.log` and
  `checks/consumer-warning-fatal.log`.
- The ordinary-import `PublicAudit.lean` passed warning-fatally. Its 14 principal axiom reports
  contain only `propext`, `Classical.choice`, and `Quot.sound`. See `checks/public-audit.log`.
- Native LocalAxioms checked 51 declarations in the two modules with zero violations. See
  `checks/native-axioms.log`.
- `python3 "$WRAP" --repo "$WT" lake lint -- --base
  8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a` passed: source/header guards, dot-notation check,
  51 declarations, 13 environment linters, no findings. The first attempt hit its 300-second command
  limit without a finding; the 334-second retry passed. See `checks/scoped-lint-retry.log`.
- The actual TauCetiTools `long_lines.py`, forbidden-construct scan, `git diff --check`, exact
  changed-file scope, clean status, and source hashes all pass. See `checks/final-state.log` and
  `checks/long-lines-final.log`.

All build/replay starts had at least 15 GiB free; disk never fell below 10 GiB. A temporary space
shortfall was respected by delaying Lean commands and deleting only generated build outputs in the
allocated worktree. Full downstream CI was not run; all specifically requested checks were run.
