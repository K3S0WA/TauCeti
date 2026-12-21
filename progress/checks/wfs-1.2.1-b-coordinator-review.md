# Coordinator review — WeakFactorizationSystems §1.2.1, Direction B

## Result and exact candidate

Accepted locally on 2026-12-21 as a complete property-level proof and selected for delivery. Final
commit `aeaa61d3e5420825f8e02defb1a3fcdb5b608a21` on branch
`al/wfs-two-variable-calculus`, base `08f33bc6416fc0dd0d21d5d737bf199d45341239`, final tree
`5ff7195f64dd482f6a145e248ff772fc4753b49d`. The two new modules are the 241-line
`TauCeti/CategoryTheory/LiftingProperties/PushoutProduct.lean` and its 44-line consumer. Main
SHA-256 is `743a9c1781269f02c8fe026937eb49599f5cf0682eeca5d49b1b46e31e2fcc0c`;
consumer SHA-256 is `934990dde46c59ada9e3bea17af9294c1e7fa51079a1a9f2091c685b714713ff`.
The worktree was clean. The earlier `0c6985bd` candidate was rejected only for unbulleted final
goals; `aeaa61d3e5` adds exactly those two bullets without changing the statement or proof.

## Statement and proof audit

`pushoutProduct` is the `ofHoms` class of all actual `F.PushoutObjObj.ι` maps, indexed by the two
morphism-property memberships and an explicit corner. The universal lifting equivalence
`hasLiftingProperty_corners_iff` is proved from the pinned
`ParametrizedAdjunction.hasLiftingProperty_iff`. The right and left closure lemmas use antitone
`rlp` and `rlp_llp_rlp`, first closing the second variable through `adjG` and then the first through
`adjH` with `sq.flip`. The final theorem converts the property-level inclusion back to literal
`K.rlp.llp sq.ι` for arbitrary `hf₁ : I₁.rlp.llp f₁`, `hf₂ : I₂.rlp.llp f₂` and supplied `sq`.

The only corner-existence assumptions are `F.ExistsPushoutObjObj I₁ I₂.rlp.llp`,
`G.ExistsPullbackObjObj I₁ K.rlp`, and `H.ExistsPullbackObjObj I₂.rlp.llp K.rlp`.
They are restricted to the maps used in transposition; no global-limit, monoidal, model-category,
smallness or accessibility typeclasses appear. There is no dependency on open PR #59146. Its
directional pullback-corner helpers are not the pushout-product class or this complete closure
theorem, and no source from that PR was used.

## Independent checks

At Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, hash-pinned direct and
copied main/consumer elaboration passed with warnings fatal. The previously failing two-target
named build then passed **1840 jobs**. The ordinary consumer imported the coordinator artifact first
on `LEAN_PATH` and exercised both closure maps and both adjoints. Five principal axiom reports
contain only `propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh
coordinator artifacts checked **35 declarations, zero violations**. Evidence:
`wfs-1.2.1-b-coordinator-{replay,consumer,axioms,hashes}.log`.

The isolated full verifier passed all six stages: cache-mathlib 7s, cache-tauceti 9s, build 167s,
test 50s and lint 383s. Receipt `aeaa61d3e542-20261221T191138-q2tytycf`, archived as
`wfs-1.2.1-b-full-receipt.json`, has `ok=true`, `complete=true`, `dirty=false`, the exact
head/base/files, and correctly checks `PushoutProduct` with 35 declarations and `Consumer` with 0.
All 79,066 modules opted into the module system. This is complete local verification, not external
CI or review.

An earlier shared-build run is **not** used as evidence: it checked the old
`MorphismProperty.WeakFactorizationSystem` module instead of these two files. That receipt is
preserved only as `wfs-1.2.1-b-invalid-shared-receipt.json`. The shared build was removed after
archiving its target artifacts and B's direct build was restored, yielding the correctly scoped
isolated receipt above; see `wfs-1.2.1-b-isolated-build-cleanup.log`.

A's shorter direct proof remains a local alternative. B was selected for its reusable property-level
statement and tighter corner hypotheses. The same-path candidates must not be stacked. The public
fork API returned 404 for B, so no public branch, PR or SUBMISSIONS entry is claimed.
