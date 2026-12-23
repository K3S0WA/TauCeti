# AL §4.1.1 Direction A — coordinator acceptance

Accepted `052b9640188cc38bee20806c9cecd168a3f9f5ab` on
`pr/functor-category-accessible`, based on `bfde00d2363d4ca03539843d9a6e4eb22b08c867`.
The exact hashes are `0e326efba523b04b8592817e438657b32458a2093897484c566dbffd89af2ee3`
for `Presentable/FunctorCategory.lean` and
`0a0e3ac2dcd7dab2a9f527bb7331905c9c112e5d70aac05c83f5642059d17270` for `Presentable/Pi.lean`.

`HasCardinalLT (Arrow C) κ` is the correct κ-smallness premise and is used to bound objects,
hom-types, composable pairs and the law index. The source/target joint inserter models
arrow-indexed families, and the `C ⊕ ComposablePair` joint equifier imposes exactly identity and
composition. `toFunctor`, `ofFunctor` and `functorCategoryEquivalence` provide a genuine strict
evaluation-compatible equivalence. Accepted joint-inserter, joint-equifier and product results
prove accessibility and both pointwise-presentability directions. The three new evaluation
helpers in `Pi.lean` have the expected component hypotheses.

The public API includes model introduction/elimination and strict evaluation equations. The
evaluation and discrete-diagram consumers are substantive, and `type_discrete_pUnit_nonvacuity`
proves accessibility and point-valued presentability at `(ℵ₁,ℵ₀)`. No stronger chain-free Arrow
accessibility result is claimed.

Independent coordinator replay passed actual `long_lines.py`, the **2,820-job --wfail** build,
both exact-source warning-fatal replays, **12** principal/helper signature/axiom reports (only
`propext`, `Classical.choice`, `Quot.sound`), native LocalAxioms (**122 declarations/zero
violations**), the focused two-module `isModule` audit, exact-base scoped lint (**122
declarations/13 environment linters/no findings**), and declaration spans at most **35/45**.
The exact two-file TauCeti-only diff is clean.

This is local acceptance, not full verification or external CI. A is selected for integration;
Direction B remains active and will be reviewed independently.
