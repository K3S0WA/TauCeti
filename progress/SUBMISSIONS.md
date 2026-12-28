# Submission branches

Updated: 2026-12-25T00:33:18Z

Each listed branch starts from current upstream main and contains only its section's Lean files and necessary
unmerged helpers. Requirements checked here: TauCeti/-only diff, at most 3000 added lines, at most
1250 lines per new file, and on the exact committed head a warning-fatal build of every changed
module, scoped lint against the exact upstream base, and an axiom check. Upstream main must be from
the last two days. The three results are archived locally; no full verifier or full receipt is
required. No pull request is opened by this programme and these local checks are not external CI.
Branches already present in this file are ordinary independent PR branches, not a stacked series;
always use the recorded upstream-base hash.

**Immutability.** After a branch is listed here, do not amend, reset, force-push, or add commits to it.
It may change only if the fork branch `claude-notes` explicitly requests that change in `NOTES.md`.
Read `NOTES.md` at every branch/target milestone. On initial inspection and again at the Quillen receipt,
GitHub reported `branch_not_found: claude-notes`; there are therefore no note-requested modifications.
That absence is not permission to imagine an instruction, nor to skip checking it again later.

**Ownership.** TauCetiRoadmap issue #7256 belongs to this programme (K3S0WA). Its targets are not taken by
others. Only targets whose statements need nothing outside upstream main are eligible; pending #61541,
#59133, or any other unmerged helper is not included silently.

## Listed branches

### `pr/quillen-adjunctions`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §2.1.1–§2.1.2.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `54d9c065e3226fc4cc60248571f1b9e342a422e4`.
- **Files:** `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`.
- **Added lines:** 387; no outside-main helper; 0 deletions outside TauCeti/.
- **Receipt:** [pr-quillen-adjunctions-receipt.json](checks/pr-quillen-adjunctions-receipt.json),
  [full log](checks/pr-quillen-adjunctions-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (34s), build (35s), test (39s), lint (188s). 52 declarations, 0 axiom violations;
  73,921 module-system declarations. Receipt id
  `54d9c065e322-20261218T170158-khxyl60i`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/equifiers-inserters`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §1.2.1–§1.2.2 and §5.1.1–§5.1.2.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `852a2192c1c3d7ebbd23db00aa79c9569c9a051e`.
- **Files:**
  - `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  - `TauCeti/CategoryTheory/Presentable/Equifier.lean`;
  - `TauCeti/CategoryTheory/Inserter/Algebra.lean`;
  - `TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean`.
- **Added lines:** 1,584 (165 + 232 + 296 + 891); every new file below 1,250 lines.
- **Receipt:** [pr-equifiers-inserters-receipt.json](checks/pr-equifiers-inserters-receipt.json),
  [full log](checks/pr-equifiers-inserters-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (35s), build (37s), test (39s), lint (171s). 418 declarations, 0 axiom violations;
  73,924 module-system declarations. Receipt id
  `852a2192c1c3-20261218T171209-pluj8k_b`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/accessible-limits`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §1.1.2–§1.1.3.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `1c03d2e5afb871f37a3f1c2c7b86850fe83b92c6`.
- **Files:**
  - `TauCeti/CategoryTheory/Presentable/OrdinalChains.lean`;
  - `TauCeti/CategoryTheory/Presentable/Pi.lean`.
- **Added lines:** 410 (59 + 351); every new file below 1,250 lines; no #59133 dependency.
- **Receipt:** [pr-accessible-limits-receipt.json](checks/pr-accessible-limits-receipt.json),
  [full log](checks/pr-accessible-limits-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (34s), build (37s), test (39s), lint (193s). 43 declarations, 0 axiom violations;
  74,478 module-system declarations. Receipt id
  `af582ece7a3b-20261218T174551-2o546wq8`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/llp-rlp-monotonicity`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §1.1.1.
- **Upstream base:** `7c1dc625ec854d7320fc94edbe033635cfcdffe3` (newest main at preparation).
- **Branch head:** `1089a27d47fd531bd9053d69206ffd0a1b4ae06c`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/Generated.lean`.
- **Added lines:** 30; no outside-main helper; neither #61541 nor #59133 is a dependency.
- **Receipt:** [pr-llp-rlp-monotonicity-receipt.json](checks/pr-llp-rlp-monotonicity-receipt.json),
  [full log](checks/pr-llp-rlp-monotonicity-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (6s),
  cache-tauceti (35s), build (47s), test (39s), lint (181s). One declaration, 0 axiom violations;
  73,921 module-system declarations. Receipt id
  `1089a27d47fd-20261218T173253-xzx37fbc`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/solution-set-condition`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §4.2.1.
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc` (main advanced during preparation).
- **Branch head:** `af582ece7a3b64e4d4c4393f8fffa08d5691ca76`.
- **Files:** `TauCeti/AlgebraicTopology/ModelCategory/SolutionSetCondition.lean`.
- **Added lines:** 119; no outside-main helper; no #61541 dependency.
- **Receipt:** [pr-solution-set-condition-receipt.json](checks/pr-solution-set-condition-receipt.json),
  [full log](checks/pr-solution-set-condition-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (35s), build (148s), test (40s), lint (202s). Six declarations, 0 axiom violations;
  74,478 module-system declarations. Receipt id
  `af582ece7a3b-20261218T174551-2o546wq8`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/factorization-endofunctors`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.1.1.
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `98c87c9cb9b286c53cd5a2affa54570040a638fb`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean`.
- **Added lines:** 145; only Mathlib helpers; no outside-main dependency.
- **Receipt:** [pr-factorization-endofunctors-receipt.json](checks/pr-factorization-endofunctors-receipt.json),
  [full log](checks/pr-factorization-endofunctors-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (35s), build (35s), test (39s), lint (178s). 32 declarations, 0 axiom violations;
  74,478 module-system declarations. Receipt id
  `98c87c9cb9b2-20261218T180044-i9g_p92m`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/lifted-classes`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §4.1.1 (both halves).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `5c43c4b4fe5e935a5c779aa9b8050913d3fb562f`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/Lifted.lean`, `RightLifted.lean`,
  `LiftedChecks.lean`, `RightLiftedChecks.lean`, `LiftingProperty.lean`, `Accessible.lean`,
  `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`, `SmallObjectArgument.lean`,
  `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`, `WeakFactorizationSystem.lean`.
  The full needed helper closure is included explicitly; no other PR is referenced as a prerequisite.
- **Added lines:** 1,503; every new file below 1,250 lines.
- **Receipt:** [pr-lifted-classes-receipt.json](checks/pr-lifted-classes-receipt.json),
  [full log](checks/pr-lifted-classes-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (57s), test (39s), lint (193s). 193 declarations, 0 axiom violations;
  74,486 module-system declarations. Receipt id
  `5c43c4b4fe5e-20261218T182452-0g57lsnp`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/factorization-realization`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.1.2.
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `400559246f53128ad86571cbe83d14189a0a0440`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/Realization.lean`,
  `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean`, and
  `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`. Both helper modules are included explicitly.
- **Added lines:** 832; every new file below 1,250 lines.
- **Receipt:** [pr-factorization-realization-receipt.json](checks/pr-factorization-realization-receipt.json),
  [full log](checks/pr-factorization-realization-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (39s), test (39s), lint (170s). 220 declarations, 0 axiom violations;
  74,480 module-system declarations. Receipt id
  `400559246f53-20261218T184206-3xexbrfw`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/accessible-wfs`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.2.1.
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `b4a085da7d6217c9e5df7165dd08103fb184bbb2`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`,
  `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`, `SmallObjectArgument.lean`,
  `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`, `WeakFactorizationSystem.lean`.
- **Added lines:** 1,076; every new file below 1,250 lines; all needed helpers included.
- **Receipt:** [pr-accessible-wfs-receipt.json](checks/pr-accessible-wfs-receipt.json),
  [full log](checks/pr-accessible-wfs-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (34s), test (38s), lint (186s). 147 declarations, 0 axiom violations;
  74,482 module-system declarations. Receipt id
  `b4a085da7d62-20261218T185400-k_fdnuao`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/accessible-products-slices`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.2.3 (products, Over and Under).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `7210ccc39b515ba6718db1bf6bf8d28606bdf6cb`.
- **Files:** `TauCeti/CategoryTheory/Comma/Pi.lean`,
  `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`, `Accessible/Comma.lean`,
  `Accessible/Pi.lean`, `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`,
  `TauCeti/CategoryTheory/Presentable/Pi.lean`, `SmallObjectArgument.lean`,
  `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`, `WeakFactorizationSystem.lean`.
  All required helpers are included.
- **Added lines:** 2,337, below the 3,000 cap; every file is below 1,250 lines.
- **Receipt:** [pr-accessible-products-slices-receipt.json](checks/pr-accessible-products-slices-receipt.json),
  [full log](checks/pr-accessible-products-slices-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (34s), test (38s), lint (179s). 323 declarations, 0 axiom violations;
  74,486 module-system declarations. Receipt id
  `7210ccc39b51-20261218T190558-0o0vf1g4`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/cloven-maps`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.1.2 helpers and §3.3.1 (not §3.3.2).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `4efdd443dce6d7b4a72d1645758fd8043065ad29`.
- **Files:** `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`,
  `TauCeti/CategoryTheory/MorphismProperty/Cloven.lean`, `ClovenChecks.lean`, `Accessible.lean`,
  `Factorization.lean`, `Realization.lean`, `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`,
  `SmallObjectArgument.lean`, `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`,
  `WeakFactorizationSystem.lean`. The companion Bool/nonidentity checks and every needed helper are included.
- **Added lines:** 2,404; all files below 1,250 lines.
- **Receipt:** [pr-cloven-maps-receipt.json](checks/pr-cloven-maps-receipt.json),
  [full log](checks/pr-cloven-maps-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (34s), test (38s), lint (181s). 452 declarations, 0 axiom violations;
  74,487 module-system declarations. Receipt id
  `4efdd443dce6-20261218T193233-uihi3hc7`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/cloven-composition-left`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.3.3 (left half).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `53c710bfaf993803badd615e6fc5c05e3a8cbf58`.
- **Files:** `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/{Cloven,ClovenChecks,ClovenComposition,ClovenCompositionChecks,Accessible,Factorization,Realization}.lean`;
  `TauCeti/CategoryTheory/Presentable/{AccessibleColimits,SmallObjectArgument}.lean`;
  `TauCeti/CategoryTheory/SmallObject/{AccessibleFactorization,WeakFactorizationSystem}.lean`.
  The cloven-map and concrete-check helpers are all included, as is the left-composition argument.
- **Added lines:** 2,744. The joint left+right bundle would be 3,035 lines, so it was split rather than weakened.
- **Receipt:** [pr-cloven-composition-left-receipt.json](checks/pr-cloven-composition-left-receipt.json),
  [full log](checks/pr-cloven-composition-left-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (34s), build (40s), test (34s), lint (175s). 489 declarations, 0 axiom violations;
  74,489 module-system declarations. Receipt id
  `53c710bfaf99-20261218T194500-efr_728d`.
- **Fork:** pushed at that exact head. Not opened as a PR and not altered after listing.

### `pr/cloven-composition-right`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §3.3.3 (right/dual half).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `e009ce55c0302ec9221d13bd35de2eb4d5cc5389`.
- **Files:** `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/{Cloven,ClovenChecks,ClovenRightComposition,ClovenRightCompositionChecks,Accessible,Factorization,Realization}.lean`;
  `TauCeti/CategoryTheory/Presentable/{AccessibleColimits,SmallObjectArgument}.lean`;
  `TauCeti/CategoryTheory/SmallObject/{AccessibleFactorization,WeakFactorizationSystem}.lean`.
  The right-composition morphism goes from the composite to the given right-cloven map; it is not
  substituted for the left theorem or a later double-category theorem.
- **Added lines:** 2,695. The joint 3,035-line bundle was split rather than reduced.
- **Receipt:** [pr-cloven-composition-right-receipt.json](checks/pr-cloven-composition-right-receipt.json),
  [full log](checks/pr-cloven-composition-right-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (35s), build (36s), test (38s), lint (167s). 494 declarations, 0 axiom violations;
  74,489 module-system declarations. Receipt id
  `e009ce55c030-20261218T195755-s314y7vs`.
- **Fork:** exists at that exact head. Not opened as a PR by this programme and not altered after listing.

### `pr/algebraic-wfs`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §5.1.1 and the supplied
  §5.2.1 accessibility definition (not the later accessibility equivalence).
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `aa61b329b47b6dd9a144c5c829824cbde134b0ae`.
- **Files:** `TauCeti/CategoryTheory/MorphismProperty/{Accessible,Algebraic,AlgebraicIdentity,Factorization}.lean`;
  `TauCeti/CategoryTheory/Presentable/{AccessibleColimits,SmallObjectArgument}.lean`;
  `TauCeti/CategoryTheory/SmallObject/{AccessibleFactorization,WeakFactorizationSystem}.lean`.
  Includes all 16 raw AWFS fields and the named identity-left construction/accessibility, not only projections.
- **Added lines:** 1,747; every file below 1,250 lines.
- **Receipt:** [pr-algebraic-wfs-receipt.json](checks/pr-algebraic-wfs-receipt.json),
  [full log](checks/pr-algebraic-wfs-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (35s), build (38s), test (38s), lint (174s). 313 declarations, 0 axiom violations;
  74,485 module-system declarations. Receipt id
  `aa61b329b47b-20261218T200535-qzdivd3m`.
- **Fork:** exists at that exact head. Not opened as a PR by this programme and not altered after listing.

### `pr/algebraic-underlying-wfs`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §5.1.2.
- **Upstream base:** `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- **Branch head:** `51ce32b526c025368c88e05477b2fd2439c0e916`.
- **Files:** `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/{Accessible,Algebraic,AlgebraicIdentity,AlgebraicUnderlying,AlgebraicUnderlyingChecks,Factorization,Realization}.lean`;
  `TauCeti/CategoryTheory/Presentable/{AccessibleColimits,SmallObjectArgument}.lean`;
  `TauCeti/CategoryTheory/SmallObject/{AccessibleFactorization,WeakFactorizationSystem}.lean`.
  Includes both retract-class definitions, exact class identities, named realized factorization and
  concrete identity/Bool positive and negative membership witnesses.
- **Added lines:** 2,859 (only 141 below the cap); every file below 1,250 lines.
- **Receipt:** [pr-algebraic-underlying-wfs-receipt.json](checks/pr-algebraic-underlying-wfs-receipt.json),
  [full log](checks/pr-algebraic-underlying-wfs-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and clean worktree: cache-mathlib (5s),
  cache-tauceti (35s), build (34s), test (38s), lint (183s). 568 declarations, 0 axiom violations;
  74,489 module-system declarations. Receipt id
  `51ce32b526c0-20261218T201218-wdfta8tx`.
- **Fork:** exists at that exact head. Not opened as a PR by this programme and not altered after listing.

### `pr/algebraic-coalgebra-double`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §5.1.3, coalgebra.
- **Upstream base:** `9c8134debbbd9deaa4c9e0b0bf056a122a438d8a` (fresh primary check during preparation).
- **Branch head:** `7361a565660c1af0b7843e0ebd1cf6154bc1f148`.
- **Files:** `TauCeti/CategoryTheory/DoubleCategory/UnderlyingSquares.lean`;
  `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/{Algebraic,Realization,Factorization}.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble{,Composition,Reconstruction,Cells,Pasting,Assembly,Category,CategoryChecks,Forgetful}.lean`.
- **Added lines:** 2,945; every file below 1,250 and every line at most 100 chars. The full retract-class
  `AlgebraicUnderlying` module is not a prerequisite: only the three projection constructors and two
  computation lemmas actually needed by the double-category proof are retained, with the full EM structure.
  The branch includes its own generic copointed/structured-lift prerequisites, not a dependency on another pr branch.
- **Receipt:** [pr-algebraic-coalgebra-double-receipt.json](checks/pr-algebraic-coalgebra-double-receipt.json),
  [full log](checks/pr-algebraic-coalgebra-double-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and fixed-head clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (36s), build (39s), test (40s), lint (194s). 602 declarations, 0 axiom violations;
  75,371 module-system declarations. Receipt id `7361a565660c-20261219T091913-i0fava4_`.
- **Scoped corrections:** f6c0e0453e42 failed four simpNF findings at a fixed head after build/test passed.
  Four `simp` attributes were removed, without changing the theorem statements. The final `7361a565660c` was
  rebuilt and passed instead of patching the old receipt. The earlier checkout-changed receipt was a setup
  failure because another sibling was prepared in the same tree, and is not cited as a pass.
- **Consumers:** checked by scoped build. The separately compiled forgetful-only consumer also passes;
  see [log](checks/pr-algebraic-coalgebra-double-forgetful-consumer.log).
- **Fork:** confirmed via the public fork branch API at exactly head `7361a565660c`. Not opened as a PR and
  not altered after listing. The companion algebra branch is independently based on the same upstream commit,
  not an ancestor or descendant of this branch.

The branches above cover the statement-checked targets that met the submission criterion at
preparation. These are **not** additional unverified compensations:

- WFS §2.1.* is not submitted. The user specifically excluded #59133 and its dependent small-object
  chain; WFS §2.1.2–2.1.4 and therefore §3.2.2 and §4.2.4 are also excluded by those prerequisites.
  The live #59133 is still open and now concerns GeneralizedCohomology Ω-spectra, so its previous
  description in this programme must not be mistaken for a current cover of WFS §2.1.1.
- MC §4.2.2 is not submitted: its direct TauCeti import is the still-open recognition work #61541,
  independently of any other small-object prerequisites. This was confirmed against current source,
  not inferred merely from its title.
- §3.3.2 is not statement checked, but the historical §5.1.3 proof block has now been solved: accepted general/self coherence and both
  double categories/functors, with independent source and 19-build replay. `pr/algebraic-coalgebra-double`
  is submitted and immutable; the independent algebra branch is fully locally verified and its receipt
  preserved at `e59d31ca6e2d`, but is not yet listed because its remote creation timed out repeatedly.
  Its publication block is a transport issue, not a remaining mathematical gap. The old failure logs
  and intentional-hole outline remain historical proof-failure records only.
- Targets subsequent to those blockers and targets already supplied on upstream main are not given
  duplicate PRs. In particular AL §1.1.1 already exists upstream. Any remaining `waiting` rows lack
  their required statement, proof or dependency at submission time.

## Explicit exclusions and blocked targets

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §5.1.3, coalgebra.
- **Upstream base:** `9c8134debbbd9deaa4c9e0b0bf056a122a438d8a` (fresh primary check during preparation).
- **Branch head:** `7361a565660c1af0b7843e0ebd1cf6154bc1f148`.
- **Files:** `TauCeti/CategoryTheory/DoubleCategory/UnderlyingSquares.lean`;
  `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/{Algebraic,Realization,Factorization}.lean`;
  `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble{,Composition,Reconstruction,Cells,Pasting,Assembly,Category,CategoryChecks,Forgetful}.lean`.
- **Added lines:** 2,945; every file below 1,250 and every line at most 100 chars. The full retract-class
  `AlgebraicUnderlying` module is not a prerequisite: only the three projection constructors and two
  computation lemmas actually needed by the double-category proof are retained, with the full EM structure.
  The branch includes its own generic copointed/structured-lift prerequisites, not a dependency on another pr branch.
- **Receipt:** [pr-algebraic-coalgebra-double-receipt.json](checks/pr-algebraic-coalgebra-double-receipt.json),
  [full log](checks/pr-algebraic-coalgebra-double-verify.log).
- **Result:** ALL LOCAL CHECKS PASS on exact head, base and fixed-head clean worktree: precheck, cache-mathlib (5s),
  cache-tauceti (36s), build (39s), test (40s), lint (194s). 602 declarations, 0 axiom violations;
  75,371 module-system declarations. Receipt id `7361a565660c-20261219T091913-i0fava4_`.
- **Scoped corrections:** f6c0e0453e42 failed four simpNF findings at a fixed head after build/test passed.
  Four `simp` attributes were removed, without changing the theorem statements. The final `7361a565660c` was
  rebuilt and passed instead of patching the old receipt. The earlier checkout-changed receipt was a setup
  failure because another sibling was prepared in the same tree, and is not cited as a pass.
- **Consumers:** checked by scoped build. The separately compiled forgetful-only consumer also passes;
  see [log](checks/pr-algebraic-coalgebra-double-forgetful-consumer.log).
- **Fork:** confirmed via the public fork branch API at exactly head `7361a565660c`. Not opened as a PR and
  not altered after listing. The companion algebra branch is independently based on the same upstream commit,
  not an ancestor or descendant of this branch.

The branches above cover the statement-checked targets that met the submission criterion at
preparation. These are **not** additional unverified compensations:

- WFS §2.1.* is not submitted. The user specifically excluded #59133 and its dependent small-object
  chain; WFS §2.1.2–2.1.4 and therefore §3.2.2 and §4.2.4 are also excluded by those prerequisites.
  The live #59133 is still open and now concerns GeneralizedCohomology Ω-spectra, so its previous
  description in this programme must not be mistaken for a current cover of WFS §2.1.1.
- MC §4.2.2 is not submitted: its direct TauCeti import is the still-open recognition work #61541,
  independently of any other small-object prerequisites. This was confirmed against current source,
  not inferred merely from its title.
- §3.3.2 is not statement checked, but the historical §5.1.3 proof block has now been solved: accepted general/self coherence and both
  double categories/functors, with independent source and 19-build replay. `pr/algebraic-coalgebra-double`
  is submitted and immutable; the independent algebra branch is fully locally verified and its receipt
  preserved at `e59d31ca6e2d`, but is not yet listed because its remote creation timed out repeatedly.
  Its publication block is a transport issue, not a remaining mathematical gap. The old failure logs
  and intentional-hole outline remain historical proof-failure records only.
- Targets subsequent to those blockers and targets already supplied on upstream main are not given
  duplicate PRs. In particular AL §1.1.1 already exists upstream. Any remaining `waiting` rows lack
  their required statement, proof or dependency at submission time.


## Requested r2 branches — 2026-12-23

These two branches are independent, single-file candidates from the same newest upstream main,
not a stacked series. Both have complete exact-head local receipts and full Q1–Q5 blocks. Their
push attempts timed out and direct public ref reads confirm that neither branch is published.

### `pr/accessibility-completeness-r2`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §7.1.3.
  `scope: AL §7.1.3 outside TauCetiRoadmap#7256`.
- **Upstream base:** `0bb1a10d622b69f3cce44c69d651ef7e03a8878b` (newest main at preparation).
- **Branch head / tree:** `71c2c0f42e5d70eefa719cc9f4b0a3cd31edc818` /
  `d4603ad266c2345053afb36ab54272a2b96491f2`.
- **Files:** only `TauCeti/CategoryTheory/Presentable/AccessibleLimits.lean`, 121 added lines,
  byte-identical to the main file at `eb6bc58d03`; no Checks or Consumer file and no outside-main helper.
- **Receipt:** [receipt/stages](checks/al-7.1.3-r2-verifier/receipt.json),
  [full wrapper log](checks/al-7.1.3-r2-full-verify.log), [monitor](checks/al-7.1.3-r2-full-monitor.log),
  [Q1–Q5](checks/al-7.1.3-r2-quality.md). Receipt id `71c2c0f42e5d-20261223T092322-_30rr0lq`.
- **Result:** ALL LOCAL CHECKS PASS on exact head/base and a clean worktree: precheck,
  cache-mathlib (14s), cache-tauceti (15s), build (161s), test (48s), lint (367s). Eight
  declarations, zero axiom violations; 82,479 module-system opt-ins; `ok=true`, `complete=true`,
  `dirty=false`. Live open-PR searches returned zero with complete results. Local checks only,
  not external CI or review.
- **Fork:** the exact-head `github_push` returned
  `service_error: github_unavailable: the platform's git did not finish in time`; direct
  `git ls-remote --heads omm pr/accessibility-completeness-r2` returned no branch. Not published,
  not opened as a PR, and not altered after listing.

### `pr/bifibrant-derivability-r2`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §1.2.2.
- **Upstream base:** `0bb1a10d622b69f3cce44c69d651ef7e03a8878b` (newest main at preparation).
- **Branch head / tree:** `092c800f3e86dc75270573bdb4466cf9a208efaf` /
  `5de1ede569eaf200fc29e85ab63bdb523be886ca`.
- **Files:** only `TauCeti/AlgebraicTopology/ModelCategory/DerivabilityStructureBifibrant.lean`,
  154 added lines; no Checks or Consumer file, no direct-constructor alternative, and no outside-main helper.
- **Receipt:** [receipt/stages](checks/mc-1.2.2-r2-verifier/receipt.json),
  [full wrapper log](checks/mc-1.2.2-r2-full-verify.log), [monitor](checks/mc-1.2.2-r2-full-monitor.log),
  [Q1–Q5](checks/mc-1.2.2-r2-quality.md). Receipt id `092c800f3e86-20261223T093911-u08unbds`.
- **Result:** ALL LOCAL CHECKS PASS on exact head/base and a clean worktree: precheck,
  cache-mathlib (10s), cache-tauceti (12s), build (163s), test (50s), lint (359s). Twenty-seven
  declarations, zero axiom violations; 82,479 module-system opt-ins; `ok=true`, `complete=true`,
  `dirty=false`. Q2 explicitly confirms that no pinned Mathlib file already has the two instances;
  live open-PR searches returned zero with complete results. Local checks only, not external CI or review.
- **Fork:** the exact-head `github_push` returned
  `service_error: github_unavailable: the platform's git did not finish in time`; direct
  `git ls-remote --heads omm pr/bifibrant-derivability-r2` returned no branch. Not published,
  not opened as a PR, and not altered after listing.


## Public-ref reconciliation — 2026-12-24T08:39:30Z

The entries above record the failed push attempts as observed on 2026-12-23. A later direct
`git ls-remote --heads omm` check, preserved in
[the reconciliation log](checks/publication-reconciliation-20261224.txt), now shows:

- `pr/bifibrant-derivability-r2` at its listed exact head
  `092c800f3e86dc75270573bdb4466cf9a208efaf`; no PR was opened by this coordinator.
- `backup/pr/bifibrant-derivability-r2` at the same head and
  `backup/pr/accessibility-completeness-r2` at `71c2c0f42e5d70eefa719cc9f4b0a3cd31edc818`.
- No ordinary `pr/accessibility-completeness-r2` ref. Its candidate remains locally preserved and
  backup-published only, not ordinarily branch-published.
- `backup/programme` at `10c4785e98c6b1c07fc1c665088b933ff828badf`, while ordinary `programme`
  remains `c70e5c16b6c81faefde35dba3325015a8aaf8a3b`.

These observations do not alter either exact-head local receipt and do not claim upstream CI or
review. No new push, PR, issue or comment was made during this reconciliation.


## Requested r3 branch — 2026-12-24

### `pr/accessibility-completeness-r3`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §7.1.3. This is the **next
  pull-request branch** and is inside TauCetiRoadmap#7256.
- **Upstream base:** `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` (newest main at preparation).
- **Branch head:** `eaf25b75ecc3c6544e7e478e260ad03250b669cc`.
- **Files:** only `TauCeti/CategoryTheory/Presentable/AccessibleLimits.lean`, 125 added lines;
  SHA-256 `b13371be42945712db710230b11e17b6c8a8897e597bd3a9e85c6e9e5e6aa7c2`.
  No Checks/Consumer module, outside-main helper or stacked dependency.
- **Requested changes:** `Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits` drops `κ`,
  regularity and value presentability, obtains a common cardinal internally with
  `ObjectProperty.le_isCardinalPresentable`, and uses
  `Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits` rather than duplicating the
  solution-set proof. Q3 now has the required counterexamples; “outside #7256” is removed.
- **Checks:** named **2,652-job `--wfail` build**, warning-fatal source replay, actual long-line
  check, ordinary-import consumer and **six** principal axiom reports (only propext,
  Classical.choice and Quot.sound), native LocalAxioms **11 declarations/zero violations**, focused
  `isModule`, exact-base lint **11 declarations/13 environment linters/no findings**, and
  conservative spans at most **27** all pass. [Q1–Q5](checks/al-7.1.3-r3-quality.md).
- **Full receipt:** **none**. A full verifier requires 75 GiB. Only 693 MiB could be recovered from
  accepted, clean, backed-up build outputs; approximately 16 GiB remained free. The second note of
  2026-12-24 at `29ecd420af` explicitly authorizes this named-build/lint/axiom fallback. No full
  verifier was run and no complete-receipt claim is made. This is not external CI or review.
- **Publication:** preserved on the local branch and in the safety bundle. Not pushed; no PR,
  issue or comment has been opened. The older r2 branch and its full receipt remain unchanged.


### `pr/sub-homotopy-colimits`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §3.1.1 and its derived-colimit
  comparison API.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `60f84620bdfbbaa174d26cf09c13c0f827868dea`.
- **Files / added lines:** `TauCeti/CategoryTheory/Localization/HomotopyColimits.lean` (530) and
  `TauCeti/CategoryTheory/Localization/HomotopyDerivedColimits.lean` (123); **653 total**.
- **Description.** Defines homotopy-colimit and homotopy-limit cocones through localization, with
  canonical comparison isomorphisms, transport, extension and precomposition invariance. Identifies
  a cocone as a homotopy colimit exactly when derived-colimit comparison is an isomorphism,
  supplying the actual comparison API used by later model-category arguments.
- **Three checks on exact head:** changed-module warning-fatal build **1,486 jobs**; exact-base lint
  **74 declarations/13 environment linters/no findings**; native LocalAxioms **75 declarations/zero
  violations**. All exact-source warning-fatal replays and actual `long_lines.py` also pass.
- **Quality pass:** [Q1–Q5](checks/sub-homotopy-colimits/QUALITY.md).
- **Verification status:** current three-check submission gate satisfied on the exact committed
  head; no full verifier or full receipt is required and no external CI is claimed. Not pushed and
  no PR, issue or comment has been opened by this coordinator.


### `pr/sub-projective-spans`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §3.2.1.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `8eb159db4aa3ea2392dbb8847a31727a6e5e51af`.
- **Files / added lines:** `TauCeti/AlgebraicTopology/ModelCategory/Projective/Arrow.lean` (416),
  `Projective/Span.lean` (561), and `Projective/Square.lean` (49); **1,026 total**.
- **Description.** Constructs the projective model structures on arrows, spans and commutative
  squares. Relative-latching maps characterize cofibrations, weak equivalences and fibrations are
  levelwise, and the cofibrant-span result identifies the canonical latching maps.
- **Three checks on exact head:** changed-module warning-fatal build **2,218 jobs**; exact-base lint
  **189 declarations/13 environment linters/no findings**; native LocalAxioms **189 declarations/
  zero violations**. All exact-source warning-fatal replays and actual `long_lines.py` also pass.
- **Quality pass:** [Q1–Q5](checks/sub-projective-spans/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-cat-presentability`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §4.3.1.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `b15bbce410fce5b22901836d7df874dfc5643187`.
- **Files / added lines:** `TauCeti/CategoryTheory/Category/Cat/FilteredColimit.lean` (630),
  `FilteredColimitComputation.lean` (131), `FilteredColimitFinite.lean` (92),
  `FilteredColimitUniversal.lean` (343), `FinitePresentable.lean` (353), and `Presentable.lean`
  (264); **1,813 total**.
- **Description.** Proves that `Cat` is locally finitely presentable and that every category with
  finitely many objects and morphisms is finitely presentable, including all six roadmap examples.
  Filtered colimits are computed through object and total-arrow quotients, with finite-presentation
  factorization and the arrow strong-generator argument supplying the main presentability results.
- **Three checks on exact head:** changed-module warning-fatal build **2,910 jobs**; exact-base lint
  **376 declarations/13 environment linters/no findings**; native LocalAxioms **379 declarations/
  zero violations**. All six exact-source warning-fatal replays, actual `long_lines.py`, and an
  ordinary-import canonical-API consumer also pass.
- **Quality pass:** [Q1–Q5](checks/sub-cat-presentability/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-algebra-equifiers`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §1.2.1–1.2.2 and §5.1.1–5.1.2.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `a173959fef08bf8ad7721c025aa6a804dc3750f2`.
- **Files / added lines:** `TauCeti/CategoryTheory/Endofunctor/Pointed.lean` (154),
  `TauCeti/CategoryTheory/Inserter/Algebra.lean` (296),
  `TauCeti/CategoryTheory/Presentable/Equifier.lean` (181), and
  `TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean` (877); **1,508 total**.
- **Description.** Defines pointed and copointed (co)algebra categories and generic/joint equifiers,
  with repleteness and preservation-sensitive colimit/limit closure. It supplies strict-over-the-base
  equivalences for endofunctor algebras and coalgebras, pointed and copointed structures, and
  monad/comonad (co)algebras as equifiers of one or exactly two pairs.
- **Three checks on exact head:** changed-module warning-fatal build **1,810 jobs**; exact-base lint
  **418 declarations/13 environment linters/no findings**; native LocalAxioms **418 declarations/zero
  violations**. All four exact-source warning-fatal replays, actual `long_lines.py`, and an
  ordinary-import six-equivalence consumer also pass.
- **Quality pass:** [Q1–Q5](checks/sub-algebra-equifiers/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-model-structure-uniqueness`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §1.1.4 and §2.3.2.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `2453ffee9c73992db80e764081e51ced12ca1e73`.
- **Files / added lines:** `TauCeti/AlgebraicTopology/ModelCategory/Localization.lean` (179) and
  `TauCeti/AlgebraicTopology/ModelCategory/ModelStructureUniqueness.lean` (383); **562 total**.
- **Description.** Proves the arbitrary-localizer characterization of weak equivalences and the
  uniqueness of a model structure determined by its cofibrations and fibrant objects. The fibration
  properties and all supporting data-class fields are recovered as part of the final equality.
- **Three checks on exact head:** changed-module warning-fatal build **1,904 jobs**; exact-base lint
  **24 declarations/13 environment linters/no findings**; native LocalAxioms **27 declarations/zero
  violations**. Both exact-source warning-fatal replays, actual `long_lines.py`, and an ordinary-import
  consumer for all three principal results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-model-structure-uniqueness/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-pushout-product`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §1.2.1.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `6ef4b41dba01556109369c976c2ff2c37110add8`.
- **Files / added lines:** `TauCeti/CategoryTheory/LiftingProperties/PushoutProduct.lean`; **241 total**.
- **Description.** Defines the actual pushout-product morphism property and proves universal lifting
  equivalence between pushout and pullback corners. It derives the property-level and explicit-corner
  two-variable closure theorems using only the required corner-existence assumptions.
- **Three checks on exact head:** changed-module warning-fatal build **1,838 jobs**; exact-base lint
  **35 declarations/13 environment linters/no findings**; native LocalAxioms **35 declarations/zero
  violations**. The exact-source warning-fatal replay, actual `long_lines.py`, and an ordinary-import
  consumer for all three principal results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-pushout-product/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-morse-triad`

- **Roadmap labels:** `Roadmap: GeometricTopology`; GeometricTopology GT1.3.1.02.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `06951e00d82b1d39231d1a8353c6e9400e7a7e3e`.
- **Files / added lines:** `TauCeti/Geometry/Manifold/Morse/Interior.lean` (120) and
  `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean` (570); **690 total**.
- **Description.** Proves the interior criticality/smoothness comparison API and constructs excellent
  Morse functions on every compact triad, including empty boundaries. Finiteness of the critical set
  and an explicit excellent function on a nondegenerate compact interval are also exposed.
- **Three checks on exact head:** changed-module warning-fatal build **12,296 jobs**; exact-base lint
  **45 declarations/13 environment linters/no findings**; native LocalAxioms **45 declarations/zero
  violations**. Both exact-source warning-fatal replays, actual `long_lines.py`, and an ordinary-import
  consumer for the general, finiteness and interval APIs also pass.
- **Quality pass:** [Q1–Q5](checks/sub-morse-triad/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-ball-exterior`

- **Roadmap labels:** `Roadmap: GeometricTopology`; GeometricTopology GT1.2.01–1.2.04.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `830d94306a2cfa80168fb010433e30de69705202`.
- **Files / added lines:** `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean` (182),
  `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean` (40), and
  `TauCeti/Geometry/Manifold/Boundary/BoundedBallExterior.lean` (758); **980 additions and three
  deletions**.
- **Description.** Constructs the bounded smooth-ball exterior with its radial atlas and proves
  compactness and connectedness of the ball exterior. It also constructs the boundary-sphere
  diffeomorphism through the radial parametrization. GT1.2.05–07 are not part of this branch.
- **Three checks on exact head:** changed-module warning-fatal build **11,280 jobs**; exact-base lint
  **208 declarations/13 environment linters/no findings**; native LocalAxioms **216 declarations/zero
  violations**. All three exact-source warning-fatal replays, actual `long_lines.py`, and an
  ordinary-import consumer for the bounded atlas and all three ball-exterior results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-ball-exterior/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-ball-exterior-boundary-sum`

- **Roadmap labels:** `Roadmap: GeometricTopology`; GeometricTopology GT1.2.08.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `d79b7326604fa226583dc5c79a01c8616bb9352a`.
- **Files / added lines:** `TauCeti/Geometry/Manifold/Boundary/BallExteriorBoundarySum.lean`;
  **947 total**.
- **Description.** Constructs the two-region atlas of a coordinate-ball exterior with ambient
  boundary and identifies its boundary with the disjoint union of the ambient boundary and round
  sphere. It includes both inverse computations, nonemptiness and ambient/radial disjointness.
- **Three checks on exact head:** changed-module warning-fatal build **11,278 jobs**; exact-base lint
  **127 declarations/13 environment linters/no findings**; native LocalAxioms **132 declarations/zero
  violations**. The exact-source warning-fatal replay, actual `long_lines.py`, and an ordinary-import
  consumer for all principal results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-ball-exterior-boundary-sum/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-accessible-pi`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §1.1.3.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `5fb5eefa7cb8c93bdfccd2e3c4bc6571b9cba3ed`.
- **Files / added lines:** `TauCeti/CategoryTheory/Presentable/Pi.lean`; **566 total**.
- **Description.** Proves componentwise presentability and accessibility in small products of
  categories, including binary-product and accessible-functor APIs. An explicit countably infinite
  counterexample shows that componentwise finite presentability does not imply it for the whole
  family. The wrapper-only `OrdinalChains.lean` is not included.
- **Three checks on exact head:** changed-module warning-fatal build **2,586 jobs**; exact-base lint
  **58 declarations/13 environment linters/no findings**; native LocalAxioms **58 declarations/zero
  violations**. The exact-source warning-fatal replay, actual `long_lines.py`, and an ordinary-import
  consumer for all principal results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-accessible-pi/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.


### `pr/sub-lifted-classes`

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §4.1.1.
- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Branch head:** `abc604d4d91b83f64dd52e7fe72711bfee3f1585`.
- **Files / added lines:** `TauCeti/CategoryTheory/MorphismProperty/Lifted.lean` (94) and
  `TauCeti/CategoryTheory/MorphismProperty/RightLifted.lean` (87); **181 total**.
- **Description.** Defines left- and right-lifted morphism classes and proves their lifting-closure
  identities by adjunction transposition. It constructs weak factorization systems from those exact
  pairs whenever the required factorization data exists.
- **Three checks on exact head:** changed-module warning-fatal build **1,842 jobs**; exact-base lint
  **14 declarations/13 environment linters/no findings**; native LocalAxioms **14 declarations/zero
  violations**. Both exact-source warning-fatal replays, actual `long_lines.py`, and an ordinary-import
  consumer for all principal results also pass.
- **Quality pass:** [Q1–Q5](checks/sub-lifted-classes/QUALITY.md).
- **Verification status:** current three-check gate satisfied on the exact committed head; no full
  verifier or full receipt is required and no external CI is claimed. Not pushed and no PR, issue
  or comment has been opened by this coordinator.

## Recovery eligibility audit — 2026-12-25T16:45Z

Upstream `a95df791fb4503b05fe4d06415952ec2dc2634cf` and the import graph in
`checks/recovery-20261225/ELIGIBILITY.md` were used. **No new branch is eligible:** no complete,
unsubmitted section has an upstream-only import closure. The eleven existing `pr/sub-*` branches
are unchanged. Each remaining proved section has the exact blocker below; "own" means an existing
programme branch, not a new stacked branch. PR-head queries at this time found #69366 open, while
the eleven `pr/sub-*` head queries had not yet returned PRs.

- MC §1.1.1 — import closure needs `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §1.1.2 — import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §1.1.3 — `DerivedComposition{,Right}.lean` needs `ModelCategory/Brown.lean`, whose import is `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §1.2.1 — `TwoVariable.lean` needs `ModelCategory/Brown.lean` and hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §1.3.1 — `ModelStructureIndependence.lean` needs `ModelCategory/Brown.lean` and hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.1.2 — already carried by the existing Quillen branch; `ModelCategory/Quillen.lean` itself waits for TauCeti#63040.
- MC §2.1.3 — `DerivedAdjunction.lean` needs `LeftDerived.lean` and `RightDerived.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.1.4 — `QuillenFibrant.lean` needs `ModelCategory/Brown.lean` and `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.2.1 — `QuillenEquivalence.lean` needs `DerivedAdjunction.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.2.2 — `QuillenEquivalenceClosure.lean` needs `QuillenEquivalence.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.3.1 — import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §2.4.1 — `QuillenBifunctor.lean` directly imports `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.1.2 — `HomotopySquare.lean` needs `HomotopyColimitsOpposite.lean` and the derived-colimit chain, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.1.3 — derived-colimit import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.1.4 — derived-colimit import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.1.5 — derived-colimit import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.2.2 — `HomotopyCocartesianPasting.lean` needs the derived-colimit chain, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.2.3 — cocartesian/projective import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.2.4 — cocartesian/projective import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.2.5 — homotopy-invariance import closure needs `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.2.6 — `Projective/WellOrder/Model.lean` needs `ModelCategory/Brown.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040 (and own `pr/sub-projective-spans` for `Projective/Span.lean`).
- MC §3.2.7 — `HomotopyCartesian.lean` needs `CofibrantSpanGluing.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.3.2 — `CofibrantPushout.lean` needs `CofibrantChangeOfBase.lean` and `HomotopyCocartesianPasting.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.3.3 — `LeftProperPushout.lean` needs `HomotopyCocartesianPasting.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.3.4 — `FibrantPullback.lean` needs `CofibrantPushout.lean`, `HomotopyCartesian.lean` and `LeftProperPushout.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §3.3.5 — `CofibrantSpanGluing.lean` needs `CofibrantPushout.lean`, hence `ModelCategory/Quillen.lean`; waits for TauCeti#63040.
- MC §4.1.1 — `Accessible.lean` needs `MorphismProperty/Accessible.lean`, then `SmallObject/AccessibleFactorization.lean` and `Presentable/SmallObjectArgument.lean`; waits for TauCeti#66097.
- MC §4.1.2 — `AccessibleFactorization.lean` needs the §4.1.1 chain and `MorphismProperty/Factorization.lean`; waits for TauCeti#66097 and the reserved own Factorization submission.
- MC §4.2.2 — `Smith.lean` needs `SolutionSetCondition.lean`, `CoproductSaturation.lean` and `Presentable/SmallObjectArgument.lean`; waits for TauCeti#66097 and the two reserved own submissions.
- MC §6.1.1 — `ModelCategory/Pi.lean` needs the §4.1.1 chain and `MorphismProperty/Accessible/Pi.lean`, ending at `Presentable/SmallObjectArgument.lean`; waits for TauCeti#66097 and own `pr/sub-accessible-pi` for `Presentable/Pi.lean`.
- AL §1.1.2 — `Presentable/OrdinalChains.lean` is not submittable: wrapper-only declarations and an anonymous example; no PR can fix this by packaging, so the wrappers must first be removed. `AccessibleColimits.lean` is only a downstream helper and does not discharge this section.
- AL §1.2.3 — `Presentable/EquifierPresentable.lean` needs `Presentable/Equifier.lean`; waits for own `pr/sub-algebra-equifiers`.
- AL §1.2.4 — `Presentable/EquifierAccessible.lean` needs `EquifierPresentable.lean` and `OrdinalChains.lean`; waits for own AL §1.2.3 and removal of the non-submittable OrdinalChains import.
- AL §1.2.5 — `Presentable/JointEquifierAccessible.lean` needs `EquifierAccessible.lean` and `Presentable/Pi.lean`; waits for own AL §1.2.4 and `pr/sub-accessible-pi`.
- AL §2.1.4 — `pr/sub-inserter-accessible` contains `Inserter/Accessible.lean` and
  `Inserter/AccessibleLimits.lean` with no `OrdinalChains` import; its exact-head three-check gate
  passed. The integrated downstream adaptation also passed. No PR has been opened by this
  coordinator.
- AL §2.1.5 — `Inserter/JointAccessibleLimits.lean` needs `Inserter/AccessibleLimits.lean` and `Presentable/Pi.lean`; waits for own AL §2.1.4 and `pr/sub-accessible-pi`.
- AL §3.1.1 — categorical-pullback accessibility needs `JointEquifierAccessible.lean`, `Inserter/AccessibleLimits.lean` and `OrdinalChains.lean`; waits for own AL §1.2.5, AL §2.1.4 and removal of the wrapper import.
- AL §3.1.2 — `Inserter/Iso/AccessibleLimits.lean` needs `Inserter/AccessibleLimits.lean` and `JointEquifierAccessible.lean`; waits for own AL §2.1.4 and AL §1.2.5 (`Iso/Basic.lean` can be carried by that package).
- AL §4.1.1 — `Presentable/FunctorCategory.lean` needs `Inserter/JointAccessibleLimits.lean` and `JointEquifierAccessible.lean`; waits for own AL §2.1.5 and AL §1.2.5.
- AL §5.2.1 — `AlgebraAccessible.lean` needs `Inserter/AccessibleLimits.lean`, `Inserter/Algebra.lean`, `AlgebraEquifiers.lean`, `JointEquifierAccessible.lean` and `OrdinalChains.lean`; waits for own AL §2.1.4, AL §1.2.5, `pr/sub-algebra-equifiers` and removal of the wrapper import.
- AL §5.2.2 — `CoalgebraAccessible.lean` has the same missing imports as AL §5.2.1; waits for the same own submissions and wrapper removal.
- AL §6.1.1 — the integrated accessible-limit package depends on AL §2.1.4, §2.1.5, §3.1.1, §3.1.2, §4.1.1 and §5.2.1–5.2.2; waits for those own submissions and removal of `OrdinalChains.lean`.
- WFS §3.2.2 — `MorphismProperty/Accessible.lean` needs `SmallObject/AccessibleFactorization.lean`, hence `Presentable/SmallObjectArgument.lean`; waits for TauCeti#66097.
- WFS §4.2.4 — `RightGenerated.lean` needs `RightLifted.lean` and `SmallObject/AccessibleFactorization.lean`; waits for own `pr/sub-lifted-classes` and TauCeti#66097.
- WFS §5.2.1 — `AlgebraicIdentity.lean` needs `MorphismProperty/Accessible.lean`, hence `Presentable/SmallObjectArgument.lean`; waits for TauCeti#66097 (the algebraic realization is already on an own branch).

Not proved and therefore not candidates: MC §4.2.3 (active; cell-presentation gaps remain), MC §5.1.1,
MC §5.1.2 and MC §6.1.2. WFS §5.1.1 is already supplied by the upstream recognition/WFS API and needs
no duplicate branch. AL §7.1.3 is already open as TauCeti#69366; MC §1.2.2 is already open as #68591.
Existing cloven/algebraic/accessible-WFS and reserved Claude branches are not recreated or modified.

### `pr/sub-solution-set-condition` — exact-head verification 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §4.2.1.
- **Upstream base:** `6b499472c3d0a85cfd01265ba898e62e04b82f77`.
- **Exact head:** `9c4727e01437e3455d8c618ae22d371cbaff76cb`.
- **Files / added lines:** 96 in `TauCeti/AlgebraicTopology/ModelCategory/SolutionSetCondition.lean`.
- **Description.** Exposes Beke's solution-set condition for morphism classes, with antitonicity,
  small-class and accessible-class solutions. The definition is exposed and no anonymous example is
  included. The exact head and ref were left unchanged.
- **Three checks on exact head:** changed-module warning-fatal build **2,618 jobs**; exact-base lint
  **4 declarations/13 environment linters/no findings**; native LocalAxioms **5 declarations/zero
  violations**. The exact-source warning-fatal replay also passes. [Q1–Q5](checks/sub-solution-set-condition/QUALITY.md).
- **Verification status:** current three-check submission gate satisfied on the exact committed
  head; no full verifier or full receipt is required and no external CI is claimed. No push, PR,
  issue or comment was made by this coordinator.

### `pr/sub-accessible-wfs` — exact-head verification 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §2.1.3, §2.1.4,
  §3.2.1 and §3.2.2.
- **Upstream base:** `6b499472c3d0a85cfd01265ba898e62e04b82f77`.
- **Exact head:** `dcef8612eeea2e1c63a236d8404021313c5caee9` (two commits, base preserved).
- **Files / added lines:** `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` (534),
  `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean` (136), and
  `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean` (174); **844 total**.
- **Description.** Constructs the named small-object functorial factorization and proves its
  middle-object functor accessible, including the cardinal and finite-filtered-colimit conclusions
  under endpoint presentability. Defines accessible weak factorization systems and proves the
  small-generated case. Includes the general accessible-colimit lemmas and the production-used
  identity-left WFS, with duplicate wrappers and test-only declarations removed.
- **Three checks on exact head:** changed-module warning-fatal build **2,722 jobs**; exact-base lint
  **127 declarations/13 environment linters/no findings**; native LocalAxioms **128 declarations/
  zero violations**. All three exact-source warning-fatal replays, actual `long_lines.py`, forbidden-
  construct checks and declaration spans (maximum 36) pass. [Q1–Q5](checks/sub-accessible-wfs/QUALITY.md).
- **Independent audits:** mathematical/hypothesis and duplicate/API audits accepted after their
  findings were applied ([mathematics](checks/sub-accessible-wfs/AUDIT_MATHEMATICAL.md),
  [API](checks/sub-accessible-wfs/AUDIT_API.md)). One expose removal was rejected by the compiler
  and reverted with the exact component-statement reason.
- **Verification status:** current three-check submission gate satisfied on the exact committed
  head; no full verifier, full receipt or external CI is claimed. No push, PR, issue or comment
  was made by this coordinator. The safety bundle was refreshed after the final head and verified.

### `pr/sub-filtered-generation` — exact-head verification 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; prerequisite of ModelCategories §4.2.4 and of
  the filtered-presentation work in AccessibleLimits.
- **Upstream base:** `a31b7cbf0fdf6b09aec33aa02e503d4375e3b711`.
- **Exact head:** `f17f4e93033edd4f1fb05e830f577d0acbcce119`.
- **Files / added lines:** `TauCeti/CategoryTheory/Presentable/FilteredClosure.lean` (215),
  `TauCeti/CategoryTheory/Presentable/FilteredSubsetPresentation.lean` (269), and
  `TauCeti/CategoryTheory/ObjectProperty/FilteredGeneration.lean` (129); **613 total**. No Consumer
  or Checks file is included.
- **Description.** Produces small closed filtered subsets, bounded filtered-subset and closed-subset
  colimit presentations, and accessibility from an essentially small filtered generator. The final
  `cardinalInd` theorem supplies the accessibility and accessible-embedding premises used by the
  left proper Smith theorem.
- **Three checks on exact head:** changed-module warning-fatal build **2,774 jobs**; exact-base lint
  **92 declarations/13 environment linters/no findings**; native LocalAxioms **93 declarations/zero
  violations**. All three exact-source warning-fatal replays, actual `long_lines.py`, forbidden-
  construct checks and declaration spans (maximum 41) pass. [Q1–Q5](checks/sub-filtered-generation/QUALITY.md).
- **Verification status:** current three-check submission gate satisfied on the exact committed
  head; no full verifier, full receipt or external CI is claimed by this coordinator. Claude has
  submitted the unchanged branch as **TauCeti#71247**. Do not change it.
- **Eligibility correction:** the earlier zero-eligibility conclusion is superseded. TauCeti#66097
  no longer blocks anything; upstream #20726 provides the locally presentable small object argument.
  Claude is submitting `pr/sub-solution-set-condition` and `pr/sub-accessible-wfs` separately.
  [Corrected audit](checks/recovery-20261225/ELIGIBILITY.md).

### `pr/sub-inserter-accessible` — exact-head verification 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §2.1.3, §2.1.4 and the
  inserter part of §6.1.1.
- **Upstream base:** `a31b7cbf0fdf6b09aec33aa02e503d4375e3b711`.
- **Exact head:** `bb61ae844dba3de3a814053820efac70dc70fed0`.
- **Files / added lines:** `TauCeti/CategoryTheory/Inserter/Accessible.lean` (352) and
  `TauCeti/CategoryTheory/Inserter/AccessibleLimits.lean` (243); **595 total**.
- **Description.** Proves accessibility of inserters and the corresponding accessible-limit results.
  Claude's cleaned branch uses the weaker hypotheses, splits the long proof, removes wrappers and
  has no `OrdinalChains` import. Luuk's submission hold for this branch is lifted.
- **Three checks on exact head:** changed-module warning-fatal build **2,642 jobs**; exact-base lint
  **37 declarations/13 environment linters/no findings**; native LocalAxioms **37 declarations/zero
  violations**. Both exact-source warning-fatal replays and the actual `long_lines.py` check pass.
  [Review](checks/sub-inserter-accessible/REVIEW.md).
- **Verification status:** the exact detached fork head passed and was not changed. No full verifier,
  full receipt or external CI is claimed. No push, PR, issue or comment was made by this coordinator.


### `pr/sub-morse-triad-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.3.1.02, repairing TauCeti#70404.
- **Upstream base:** `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`.
- **Exact head:** `0b4c775a26ae89ecbef541cb9086d6c72f160385`.
- **Files / added lines:** 31 in `TauCeti/Algebra/Order/Ring/Basic.lean`, 37 in
  `TauCeti/Geometry/Manifold/Boundary/Interior.lean`, 66 in
  `TauCeti/Geometry/Manifold/Morse/Interior.lean`, 38 in
  `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean`, 454 in
  `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean`, and 12 in
  `TauCeti/Topology/Algebra/Support.lean`; **638 additions and 1 deletion**.
- **Description.** Consolidates the excellent-triad existence API and constructs the seed on a
  Hausdorff sigma-compact manifold using the direct endpoint-fibre argument. Adds the reviewed
  interior extension and Morse APIs, interior support of the perturbation, first-differentiability
  critical-point lemmas, evaluation equations and Hirsch references. No collar or gluing result is
  included, and the original `pr/sub-morse-triad` is unchanged.
- **Three checks on exact head:** changed-module warning-fatal build **12,772 jobs**; exact-base
  lint **218 declarations/13 environment linters/no findings**; native LocalAxioms **223
  declarations/zero violations**. All six exact-source replays and both ordinary-import consumers
  pass. [Coordinator review](checks/sub-morse-triad-r1/REVIEW.md);
  [Q1–Q5](checks/sub-morse-triad-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head. No full verifier, external CI, push, PR, issue or comment was made by this
  coordinator. Claude pushes it to TauCeti#70404. The safety bundle was refreshed after the result.


### `pr/sub-projective-spans-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §3.2.1, repairing
  TauCeti#70398.
- **Upstream base:** `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`.
- **Exact head:** `908d6428e525387a6439adece49f2a72310682c4`.
- **Files / added lines:** `TauCeti/CategoryTheory/MorphismProperty/FunctorCategory.lean` (73),
  `TauCeti/AlgebraicTopology/ModelCategory/Projective/Arrow.lean` (485),
  `TauCeti/AlgebraicTopology/ModelCategory/Projective/Span.lean` (497), and
  `TauCeti/AlgebraicTopology/ModelCategory/Projective/Square.lean` (162); **1,217 total**.
- **Description.** Supplies projective model structures on arrows, spans and squares, with
  levelwise weak equivalences and fibrations and relative-latching descriptions of cofibrations
  and trivial cofibrations. The repair shares general-leg proofs, transports the square structure
  through Mathlib's square equivalence, scopes the model structures, weakens factorization
  hypotheses and adds the cofibration/cofibrant APIs. The original `pr/sub-projective-spans` is
  unchanged.
- **Three checks on exact head:** changed-module warning-fatal build **2,224 jobs**; exact-base
  lint **220 declarations/13 environment linters/no findings**; native LocalAxioms **220
  declarations/zero violations**. All four exact-source replays and three ordinary-import
  consumers pass. [Coordinator review](checks/sub-projective-spans-r1/REVIEW.md);
  [Q1–Q5](checks/sub-projective-spans-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head. No full verifier, external CI, push, PR, issue or comment was made by this
  coordinator. Claude pushes it to TauCeti#70398. The safety bundle was refreshed after the result.


### `pr/sub-accessible-wfs-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; WeakFactorizationSystems §2.1.3, §2.1.4,
  §3.2.1 and §3.2.2, repairing TauCeti#71090.
- **Upstream base:** `c7483bbfab1e53caab482e0efec3939a7ed90ee5`.
- **Exact head:** `7c662bc31f19fe48c3ee41933ab1776edcc3d9cc`.
- **Files / added lines:** 37 in `TauCeti/CategoryTheory/Comma/Arrow/Basic.lean`, 9 in
  `TauCeti/CategoryTheory/Limits/Shapes/Products.lean`, 118 in
  `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`, 41 in
  `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`, 49 in
  `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`, 42 in
  `TauCeti/CategoryTheory/Presentable/ShrinkYoneda.lean`, 479 in
  `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`, and 37 in
  `TauCeti/CategoryTheory/SmallObject/LocallyPresentable.lean`; **811 additions and 1 deletion**.
- **Description.** Proves accessible weak factorization systems from small families and the
  identity-left system, with an explicit accessible small-object middle-object functor. The repair
  reuses Mathlib's closure of colimit-preserving functors under colimits, moves generic APIs to
  canonical files, exposes factorization equations and removes filtered-colimit and duplicate
  hypotheses. The original `pr/sub-accessible-wfs` is unchanged.
- **Three checks on exact head:** changed-module warning-fatal build **2,926 jobs**; exact-base
  lint **206 declarations/13 environment linters/no findings**; native LocalAxioms **207
  declarations/zero violations**. All eight exact-source replays and both ordinary consumers pass;
  nine principal axiom reports are standard-only. [Coordinator review](checks/sub-accessible-wfs-r1/REVIEW.md);
  [Q1–Q5](checks/sub-accessible-wfs-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head. No full verifier, external CI, push, PR, issue or comment was made by this
  coordinator. Claude pushes it to TauCeti#71090. The safety bundle was refreshed after the result.


### `pr/sub-inserter-accessible-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; AccessibleLimits §2.1.3, §2.1.4 and the
  inserter part of §6.1.1, repairing TauCeti#71118.
- **Upstream base:** `c7483bbfab1e53caab482e0efec3939a7ed90ee5`.
- **Exact head:** `bfba93d627e628beb1f5ab13a2b49a46fa9c3366`.
- **Files / added lines:** `TauCeti/CategoryTheory/Inserter/Accessible/Basic.lean` (316),
  `TauCeti/CategoryTheory/Inserter/Accessible/Limits.lean` (205),
  `TauCeti/CategoryTheory/Inserter/Small.lean` (54), and
  `TauCeti/CategoryTheory/Presentable/Dense.lean` (60); **635 total** relative to the exact
  upstream base, where these four paths do not exist.
- **Description.** Repairs the inserter accessibility API and proof organization. The modules move
  under `Inserter/Accessible/`, generic smallness facts and common-stage construction have canonical
  homes, empty-family finality and coequalization use the general APIs, and the unconditional
  accessibility results are instances. Predicate-first renames, documentation, attribution and Q3
  dispositions are included. The original submission commit `bb61ae844dba…` is preserved unchanged
  as an ancestor.
- **Three checks on exact head:** changed-module warning-fatal build **2,638 jobs**; exact-base lint
  **38 declarations/13 environment linters/no findings**; native LocalAxioms **38 declarations/zero
  violations**. All four exact-source replays, the ordinary-import consumer and nine standard-only
  principal axiom reports pass. Actual long lines pass and declaration spans are at most **49**.
  [Coordinator review](checks/sub-inserter-accessible-r1/REVIEW.md);
  [Q1–Q5](checks/sub-inserter-accessible-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head after correcting the prior Q5 span violation. No full verifier, full-library
  build, external CI, push, PR, issue or comment was made by this coordinator. Claude pushes it to
  TauCeti#71118. The safety bundle was refreshed after the result.


### `pr/sub-homotopy-colimits-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §3.1.1–§3.1.3, repairing
  TauCeti#70397.
- **Upstream base:** `c7483bbfab1e53caab482e0efec3939a7ed90ee5`.
- **Exact head:** `ed78985d5ff53b1ac4a118db62cdc0b5b3e799bf`.
- **Files / added lines:** `TauCeti/CategoryTheory/Limits/HasLimits.lean` (35),
  `TauCeti/CategoryTheory/Localization/HomEquiv.lean` (68),
  `TauCeti/CategoryTheory/Localization/HomotopyColimits.lean` (727), and
  `TauCeti/CategoryTheory/Localization/HomotopyDerivedColimits.lean` (114); **944 total**.
- **Description.** Repairs the homotopy-(co)limit localization API. General constructions have
  canonical homes, indexing-category universes are independent, implementation bodies are opaque,
  cancellation uses Mathlib's shared API, and the derived criterion drops its unused derived
  functor premise. The complete limit-side characteristic API and accepted simp computation rules
  are included. Original `pr/sub-homotopy-colimits` remains unchanged at `60f84620bd…`.
- **Three checks on exact head:** changed-module warning-fatal build **1,490 jobs**; exact-base lint
  **97 declarations/13 environment linters/no findings**; native LocalAxioms **98 declarations/zero
  violations**. All four exact-source replays, both ordinary consumers and eight standard-only
  principal axiom reports pass. Actual long lines pass and declaration spans are at most **30**.
  [Coordinator review](checks/sub-homotopy-colimits-r1/REVIEW.md);
  [Q1–Q5](checks/sub-homotopy-colimits-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head. No full verifier, full-library build, external CI, push, PR, issue or
  comment was made by this coordinator. Claude pushes it to TauCeti#70397. The safety bundle was
  refreshed after the result.


### `pr/sub-ball-exterior-boundary-sum-r1` — exact-head review repair 2026-12-26

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.2.08, repairing TauCeti#70406.
- **Upstream base:** `c7483bbfab1e53caab482e0efec3939a7ed90ee5`.
- **Exact head:** `98307def922b26dc8c7a1fcf9680eb199c755a41`.
- **File / added lines:** `TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean` (1008).
- **Description.** Repairs the two-region ball-exterior atlas and boundary-sum diffeomorphism.
  Only the new module moved; `Boundary/BallExterior.lean` is unchanged for #70405. The repair adds
  the public smooth subtype inclusion, removes duplicate APIs and unnecessary nonemptiness
  hypotheses, constructs the nonemptiness witness directly, and factors the chart calculations.
  Original `pr/sub-ball-exterior-boundary-sum` remains unchanged at `d79b732660…`.
- **Three checks on exact head:** changed-module warning-fatal build **11,896 jobs**; exact-base
  lint **132 declarations/13 environment linters/no findings**; native LocalAxioms **136
  declarations/zero violations**. The exact-source replay, ordinary consumer and eleven
  standard-only principal axiom reports pass. Actual long lines pass and declaration spans are at
  most **50**. [Coordinator review](checks/sub-ball-exterior-boundary-sum-r1/REVIEW.md);
  [Q1–Q5](checks/sub-ball-exterior-boundary-sum-r1/QUALITY.md).
- **Verification status:** the requested new branch passed the complete three-check gate on the
  exact committed head. No full verifier, full-library build, external CI, push, PR, issue or
  comment was made by this coordinator. Claude pushes it to TauCeti#70406. The safety bundle was
  refreshed after the result.


### `pr/sub-filtered-generation-r1` — exact-head eighth-note repair 2026-12-27

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §4.2.4 only, repairing
  TauCeti#71247.
- **Original head:** `f17f4e93033edd4f1fb05e830f577d0acbcce119`.
- **Merged upstream base:** `017645e1e702a05c75900a92601120c608b8fde3`.
- **Merge commit:** `5740f4547e0e9596f4c9a7edcd71de6963c523b2`.
- **Exact head:** `914c58e61630d41f07d68eaf75a58c8928ee9a34`.
- **Files / added lines:** `TauCeti/CategoryTheory/ObjectProperty/FilteredGeneration.lean` (127)
  and `TauCeti/CategoryTheory/Presentable/FilteredSubsetPresentation.lean` (210); **337 total**.
- **Description.** Generalizes small filtered generation from `ℵ₀` to regular `κ₁`, assumes only
  `κ₁`-filtered colimits, refines presentations by bounded filtered subpresentations, and proves
  accessibility through a presentable `cardinalInd` presentation. The PR is restricted to the
  MC §4.2.4 prerequisite: `FilteredClosure.lean` and all `ClosedSubset` material are absent and
  remain preserved byte-identically on `programme`. The original submission ref is unchanged.
- **Three checks on exact head:** two-module warning-fatal build **2,772 jobs**; exact-base lint
  **55 declarations/13 environment linters/no findings**; native LocalAxioms **59 declarations/zero
  violations**. Both exact-source replays, the external six-module overlay, generalized API and
  `LeftProperSmith` `ℵ₀` consumers, eight standard-only principal reports, actual long lines and
  declaration spans at most **35** pass. [Coordinator review](checks/sub-filtered-generation-r1/REVIEW.md);
  [Q1–Q5](checks/sub-filtered-generation-r1/QUALITY.md).
- **Verification status:** accepted locally by the coordinator. The downstream overlay confirms the
  `LeftProperSmith` application with explicit `ℵ₀` specialization. No full verifier, external CI,
  push, PR, issue or comment was performed by this coordinator. The repair is ready for Claude to
  apply to TauCeti#71247. The safety bundle was refreshed after the result.


### `pr/sub-ball-exterior-boundary-sum-r2` — exact-head eighth-note repair 2026-12-27

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.2.08, repairing TauCeti#70406.
- **Original / immutable r1:** `d79b7326604fa226583dc5c79a01c8616bb9352a` and
  `98307def922b26dc8c7a1fcf9680eb199c755a41`, both unchanged.
- **Merged upstream base:** `017645e1e702a05c75900a92601120c608b8fde3`.
- **Merge commit:** `2fb7318c3f1ec7e4f5758fe81e51345c296fec8c`.
- **Exact head:** `35da391c373cdcbb2434f0ecb4a89000d5fbbc58`.
- **Files / additions:** `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean` (+39/−23),
  `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean` (+7/−5), and new
  `TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean` (798 lines); **+844/−28**.
- **Description.** Shares one canonical `BicollarSide` collar-piece/chart API without fixed ambient
  charts and consumes it for the unit sphere, `sphereBicollar`, and `ballExterior`, removing the
  duplicated specialized chart proofs. `BallExterior.lean` has only the arbitrary-target-model
  local-diffeomorphism and public-openness edits. No new collar or gluing result is introduced.
- **Three checks on exact head:** three-module warning-fatal build **11,962 jobs**; exact-base lint
  **196 declarations/13 environment linters/no findings**; native LocalAxioms **207 declarations/zero
  violations**. All three exact-source replays, the ordinary shared-chart/boundary-sum consumer and
  **28 standard-only reports** pass. Actual long lines pass; declaration-span maxima are **50/28/49**.
  [Coordinator review](checks/sub-ball-exterior-boundary-sum-r2/REVIEW.md);
  [Q1–Q5](checks/sub-ball-exterior-boundary-sum-r2/QUALITY.md).
- **#70405 compatibility:** final `git merge-tree --write-tree --name-only HEAD 50a4fbd34c…` exits 0
  with exact output `e26160b4103a0069cb8beaa70598b7fbfbce4a31`, no conflicts; #70405 unchanged.
- **Verification status:** accepted locally by the coordinator. No full verifier, external CI, push,
  PR, issue or comment was performed by this coordinator. The repair is ready for Claude to apply
  to TauCeti#70406. The safety bundle was refreshed after the result.


### `pr/sub-ball-exterior-r2` — exact-head second-note repair 2026-12-27

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.2.01–1.2.04, repairing TauCeti#70405.
- **Original PR head:** `50a4fbd34cf2534d48b41206531178d9e1361f5e`.
- **Merged upstream base:** `017645e1e702a05c75900a92601120c608b8fde3`.
- **Merge commit:** `72a9c37eff0c45c7cebc7363b8197073a349221c`.
- **Exact head:** `23d6fe21e8491c9414c7f7f907f27d62661768f8`.
- **Files / additions:** `Analysis/Normed/Module/Ball/Homeomorph.lean` (+156),
  `Analysis/Normed/Module/Ball/Opens.lean` (+8),
  `Geometry/Manifold/Boundary/BallExterior.lean` (+181/−2),
  `Geometry/Manifold/Boundary/BicollarSide.lean` (+40/−2),
  `Geometry/Manifold/Boundary/BoundedBallExterior.lean` (+533), and new
  `Geometry/Manifold/LocalDiffeomorph/Ball.lean` (56 lines); **+974/−4 total**.
- **Description.** Moves the literal open-ball/radial API to canonical modules, generalizes the
  bounded exterior and radial atlas to `C^k`, derives the dimension `Fact` internally, and makes
  the four requested visibility edits. The original smooth statements follow at `k = ∞`. Both
  proposed simp attributes were omitted after actual `simpNF` rejected them, as the finding
  permitted. No compatibility wrappers or new collar/gluing declarations were added.
- **Three checks on exact head:** six-module warning-fatal build **11,974 jobs**; exact-base lint
  **299 declarations/13 environment linters/no findings**; native LocalAxioms **310
  declarations/zero violations**. All six exact-source replays, the ordinary-import finite-`C¹`
  consumer, **27 standard-only reports**, negative private-name checks, actual long lines and Q5
  pass. [Coordinator review](checks/sub-ball-exterior-r2/REVIEW.md);
  [Q1–Q5](checks/sub-ball-exterior-r2/QUALITY.md).
- **#70406 compatibility:** final `git merge-tree --write-tree --name-only HEAD 35da391c373c…`
  exits 0 with exact output `86d98f1af003b30e13268a164d328411b2bb93c1`, no conflicts.
- **Verification status:** accepted locally by the coordinator and independently source-audited by
  Ultramath `smy5dh4l9`. No full verifier, external CI, push, PR, issue or comment was performed.
  The repair is ready for Claude to apply to TauCeti#70405. The safety bundle is refreshed after
  this result.


### `pr/sub-morse-triad-r2` — exact-head second-review repair 2026-12-27

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.3.1.02, repairing TauCeti#70404.
- **Merged upstream base:** `c564c6809e20ce0e993ffd41f1f2b6197a11b1ac`.
- **Exact head:** `0b0c7c29f51bc69991acbaace1d95499f88a4ea3`, one commit over merge head
  `7a47e5a960ea755156cd8f896b14822c7bf31d4c`.
- **Files / additions:** `TauCeti/Algebra/Order/Ring/Basic.lean` (+33),
  `TauCeti/Geometry/Manifold/Boundary/Interior.lean` (+16),
  `TauCeti/Geometry/Manifold/Morse/Interior.lean` (+44),
  `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean` (+55/−1),
  new `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean` (460 lines), and
  `TauCeti/Topology/Algebra/Support.lean` (+12); **+620/−1 total**.
- **Description.** Implements the seven-rubric second-review repair: direct interior `MapsTo`
  replacement data, weaker boundary inclusion, generalized interpolation and interior-Morse APIs,
  pointwise endpoint bounds, canonical line-map and extension-composition APIs, and corrected
  placement, names and documentation. The Euclidean boundary-defining-function results retain their
  proper scope, and no collar, gluing or handle result is added.
- **Exact-head checks:** six-module ordinary build **12,898 jobs**; all six exact-source
  warning-fatal replays; exact-base scoped lint **225 declarations/13 environment linters/no
  findings**; native LocalAxioms **230 declarations/zero violations**. The ordinary-import consumer
  passes with **15 standard-only axiom reports**. Actual long lines and declaration spans at most 50
  also pass. [Coordinator review](checks/sub-morse-triad-r2/REVIEW.md);
  [Q1–Q5](checks/sub-morse-triad-r2/QUALITY.md).
- **Verification status:** accepted locally by the coordinator. `boundaryHeight` and
  `triadInterpolation` require `@[expose]` for their exported defining equations at Lean 4.38.0-rc2.
  A separate global `lake build --wfail` is **not claimed to pass**: it replays pre-existing Mathlib
  bibliography warnings and exits 1. The successful ordinary build and all six direct warning-fatal
  replays are recorded separately. No full verifier, external CI, push, PR, issue or comment was
  performed. The repair is ready for Claude to apply to TauCeti#70404. The safety bundle is
  refreshed after this result.


### `pr/sub-ball-exterior-boundary-sum-r3` — exact-head second-review repair 2026-12-27

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.2.08, repairing TauCeti#70406.
- **PR head / clean start:** `91729a749cc2ee9c60825982d6101c82ba2d71e7` and merge
  `cd078cc4917472ac9a19bc095b808d31c0e9b993` with upstream main.
- **Exact upstream base:** `47b8dff129a73cc13dc623c8148b27374112d02d`.
- **Exact accepted head:** `8ef3d31a5b2f3a11139f8d67109652b4d123afa0`.
- **Files / additions:** `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean` (+382/−259),
  `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean` (+7/−5, inherited and not edited in r3),
  new `TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean` (574 lines), and
  `TauCeti/Geometry/Manifold/Boundary/Collar/Basic.lean` (+8); **+971/−264 total**.
- **Description.** Replaces the two specialized chart constructions by one generic off-collar chart
  and atlas, with source/target and four transition lemmas and manifold/inclusion/boundary/interior
  assembly. Specializes it to the existing side API and the ball exterior. All five public
  diffeomorphism statements use `hk0`; application lemmas take explicit witnesses. Includes the
  exterior interior, required simp lemmas, `Topology.IsOpenEmbedding` placement and names, four
  import removals and documentation fixes. No additional collar, gluing, handle,
  tubular-neighbourhood or connected-sum result is added.
- **Three checks on exact head, independently rerun by the coordinator:** four-module warning-fatal
  build **11,998 jobs**; exact-base scoped lint **235 declarations/15 documentation checks/13
  environment linters/no findings**; native LocalAxioms **242 declarations/zero violations**. All
  four exact-source replays and the ordinary-import consumer with **32 standard-only reports** also
  pass. Actual long lines pass; comment-aware span maxima are **50/43/28/47**. [Member review and
  Q1–Q5](checks/sub-ball-exterior-boundary-sum-r3/REVIEW.md) and
  [independent logs](checks/sub-ball-exterior-boundary-sum-r3/coordinator/).
- **Quality pass:**
  - Q1 Mathlib duplicates: **checked** — no matching declarations in pinned Mathlib; existing
    maximal-atlas, `IsLocalDiffeomorph.preimage_interior`, collar and partial-homeomorphism APIs are
    used rather than reproved.
  - Q2 Tau Ceti duplicates: **checked** — no exact-base duplicates; open-PR searches returned only
    TauCeti#70406 itself or no result. No compatibility alias or second chart implementation is added.
  - Q3 Hypotheses: **declined** — each premise is audited in `QUALITY.md`, with a direct disjointness
    counterexample and explicit declines for unconstructed typeclass/smoothness counterexamples.
    `hk0` is used for the chosen interior derivation and is not asserted to be independently necessary.
  - Q4 Section variables: **checked** — generic off-collar results have no fixed ambient chart,
    off/off transitions omit the unused topology/chart on `N`, and all five public statements contain
    `hk0` rather than `hφi`. Warning-fatal build/replay and scoped lint report no unused-argument finding.
  - Q5 Proof lengths: **checked** — span maxima **50/43/28/47**, all at most 50; actual long lines
    pass; `BoundarySum.lean` is 574 lines and the PR adds 971 lines, within the file and PR caps.
- **Verification status:** accepted locally by the coordinator after an independent exact-head gate.
  No full verifier, external CI, PR, issue or comment was performed. Publication via `github_push`
  returned `service_error: github_unavailable: the platform's git did not finish in time`; the
  public r3 ref is absent, so no push is claimed. The safety bundle was refreshed after the result.


### `pr/sub-cat-model` — canonical model structure on categories 2026-12-28

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; MC §4.3.2 restricted to the model structure
  and bifibrancy.
- **Exact upstream base:** `4deea3d41f597524d7b6cdd6b61674423567a762`.
- **Exact head:** `b838936d0993d1e237a62dac3890405d3a1809a0`.
- **Files / additions:** new `TauCeti/AlgebraicTopology/ModelCategory/Cat.lean` (859 lines), new
  `TauCeti/CategoryTheory/Functor/Retract.lean` (174), and
  `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean` (+30); **+1063/−0 total**.
- **Description.** Rezk's canonical model structure on `Cat`: weak equivalences are equivalences,
  cofibrations are injective on objects, fibrations are isofibrations, and every object is cofibrant
  and fibrant. The cylinder/path constructions work for arbitrary categories and universes;
  `IsIsofibration.obj_surjective` assumes only essential surjectivity, `injectiveOnObjects` is the
  inverse image along `Cat.objects`, and the four retract properties have public general lemmas.
- **Explicit exclusions.** Properness, `Cat/Generating.lean`, `Cat/Generators.lean`, and
  combinatoriality are left out until their prerequisites are merged. No properness instance,
  generator theorem, small-object input, or combinatorial package is included.
- **Exact-head three-check submission gate:** warning-fatal three-module build **2,762 jobs**;
  exact-base scoped lint **204 declarations/23 documentation checks/13 environment linters/zero new
  findings**; native LocalAxioms **205 declarations/zero violations**. All three changed-source
  warning-fatal replays also pass. The ordinary-import consumer passes with **24 standard-only axiom
  reports**, covering general-universe cylinder/path constructions, class equations and bifibrancy.
  Long lines pass; declaration spans are Cat 95/max 39, retracts 5/max 43, isofibration 25/max 22,
  consumer 10/max 29.
- **Quality pass:** Q1/Q2 exact-name and statement searches on upstream main, pinned Mathlib and open
  PRs found no competing implementation. Q3 is `checked` and covers every declaration and instance,
  including private lifting helpers, with `declined` entries for unconstructed minimality examples.
  Q4 is `checked`: independent general universes, a `Type 0` instantiation, `Cat.objects` inverse
  image and no `@[expose]` on `modelCategory`. Q5 is `checked`: all spans at most 43 and all lines at
  most 100 characters. See `checks/sub-cat-model/{REVIEW,QUALITY}.md` and the final logs.
- **Verification status:** accepted for submission locally. No full verifier, external CI, push, PR,
  issue or comment was performed. The public branch is not claimed. The safety bundle is refreshed
  with this exact branch and head.


### `pr/sub-ball-exterior-r3` — third-review bounded ball exterior repair 2026-12-28

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.2.01–1.2.04, repairing TauCeti#70405.
- **Original PR head:** `06095834422c706533715fe2dfa49f190d2639e1`.
- **Upstream base and merge:** upstream main `889d196cf3a0de6adc10f4af973ade7627be7052`, merged as
  `dd26dc68365111eccbb57cb23c9f3a6e95bd9d29`.
- **Exact head:** `b215155384b0bac8d1bb5a0cd0a0779138739fe6`.
- **Files / additions:** `Analysis/Normed/Module/Ball/Opens.lean`, `Ball/Homeomorph.lean`,
  `Geometry/Manifold/Boundary/BallExterior.lean`, `Boundary/BoundedBallExterior.lean`, and
  `Geometry/Manifold/LocalDiffeomorph/Ball.lean`; **+230/−286 across five existing files**.
  `BoundarySum.lean` and all #70406 content are untouched.
- **Description.** Generalizes the embedded-image API to arbitrary dimensions while retaining the
  radial construction in dimension `m + 1`. The public charted space uses `[NeZero n]` and `1 < R`;
  successor implementations are private and joined by an `rfl` lemma. Removes unused manifold
  instances and the annulus API, moves the radial norm/time lemmas to their canonical home, adds
  the `openBall` membership/unit-ball lemmas, removes the unnecessary local-diffeomorphism
  `import all`, and completes the requested documentation changes.
- **Quality pass:** Q1–Q5 covers all **51** added or changed declarations, including private
  helpers. Q1–Q2 checked against current upstream, pinned Mathlib, the accepted r2 source, and the
  public PR head. Q3 supplies explicit counterexamples for the numerical hypotheses and specific
  `declined` reasons for structural hypotheses. Q4 checks arbitrary dimensions/universes and the
  ordinary-import one-dimensional consumer, plus the private-name negative consumer. Q5 passes:
  every new or changed declaration has span at most 28; the inherited
  `ballExteriorBoundaryDiffeomorph` span 51 is unchanged. See
  `checks/sub-ball-exterior-r3/{REVIEW,QUALITY}.md`.
- **Verification status:** accepted locally. Exact-head **12,078-job build**, five source replays,
  **27 standard-only reports**, native LocalAxioms **241/0**, focused module-system check, and
  exact-base scoped lint **234 declarations/zero new findings**. No full verifier or external CI was
  performed. Claude subsequently pushed this work to TauCeti#70405 as `4b6caa48e3`; no push was made
  from this chat. The safety bundle is refreshed after this result.


### `pr/sub-morse-triad-r3` — third-review Morse triad repair 2026-12-28

- **Roadmap labels:** `Roadmap: GeometricTopology`; GT1.3.1.02, repairing TauCeti#70404.
- **Public predecessor:** `d81df7aac147a389ab3ba94ee39bc5c95ca31cdb`.
- **Upstream base:** `889d196cf3a0de6adc10f4af973ade7627be7052`; clean merge
  `5d1114ddbb9089618b52ab06c62afda3c67eba79`.
- **Exact head:** `4c2bfdc499deae0c61c9ad81510f889a1be561bc`.
- **Files / additions:** `Algebra/Order/Ring/Basic.lean`, `Geometry/Manifold/Boundary/Interior.lean`,
  `Morse/CriticalPoints.lean`, `Morse/Interior.lean`, `Morse/Triad/Basic.lean`,
  `Morse/Triad/Existence.lean`, and `Topology/Algebra/Support.lean`; **+613/−6 across seven existing
  files**. No new file and no coordinator path is included in the branch diff.
- **Description.** Implements every fourteenth-note part-A repair: general manifold-free interior
  restriction equivalences, removal of the manifold premise/import, relocation of
  `criticalPoints_const_sub`, private documented interpolation, the eventual-equality triad
  criterion, ordered-ring generalization and the exact support proof. The three existence theorems
  and concrete interval witness remain public. No collar, gluing, handle or other result is added.
- **Quality pass:** Q1–Q5 covers every added/changed declaration including private helpers, with
  specific `declined` reasons and eight independently checked exact-rational ordered-ring
  counterexamples. Q4 includes the explicit omission of the newly unused `IsManifold` instance. Q5
  gives every changed declaration span at most 48; the inherited Boundary/Interior parser artifact is
  documented separately. See `checks/sub-morse-triad-r3/{REVIEW,QUALITY,MEMBER-REPORT}.md`.
- **Verification status:** accepted locally by the coordinator after a complete exact-head gate:
  **13,012-job** warning-fatal build, seven warning-fatal source replays, ordinary-import consumer
  with **15 standard-only reports**, **23** inaccessible private/deleted names, native LocalAxioms
  **337/0**, focused seven-module module-system check, and exact-base scoped lint
  **329 declarations/zero new findings**. No full verifier, external CI, push, PR, issue or comment
  was performed. The safety bundle was refreshed after acceptance.


### `wfs/lifted-weak-factorization` — lifted factorizations are WFS 2026-12-28

- **Roadmap labels:** `Roadmap: WeakFactorizationSystems`; WFS §4.2.2 (GKR Proposition 2.17 and dual).
- **Upstream base:** accepted §4.2.1 head `2de8e7ccdbb5f82ad5d80c3110f8c4edb041f6e6`.
- **Exact head:** `97470e1b997e8fe16b206699936724fff8ccc0af`; `integrated/mc-cat-model` is at the
  same head after a fast-forward integration.
- **Files / additions:** new `TauCeti/CategoryTheory/MorphismProperty/LeftLiftedWeakFactorization.lean`
  (971 lines) and `RightLiftedWeakFactorization.lean` (917 lines); **+1888/−0**.
- **Description.** Proves the actual lifted second-factor RLP and dual first-factor LLP using strict
  cloven composition and normalized adjunction terminality. Packages exact functorial factorization
  data, HasFactorization and WFS declarations in explicit-adjunction and chosen forms, with full
  computation APIs and no duplicate class-identity proof.
- **Quality pass:** Q1–Q5 covers all **176 declarations**, including private helpers and instances.
  Q3 gives declaration-specific reasons for each retained hypothesis and instance. Q4 checks explicit
  versus chosen adjunction hypotheses, and Q5 gives spans at most 44 and lines at most 100 characters.
  See `checks/wfs-4.2.2/{REVIEW,QUALITY}.md`.
- **Verification status:** accepted locally and integrated. Independent exact-head **3,150-job** build,
  both source replays, general and concrete `Type 0` consumers, eight simp checks, **24 standard-only
  reports**, native LocalAxioms **236/0**, focused module-system, and exact-base scoped lint
  **234 declarations/zero new findings**. No full verifier, external CI, push, PR, issue or comment
  was performed. The safety bundle was refreshed after acceptance and integration.


### `wfs/accessible-lifting` — accessible left and right lifting 2026-12-28

- **Roadmap labels:** `Roadmap: WeakFactorizationSystems`; WFS §4.2.3 (GKR Theorem 2.6 and dual).
- **Upstream base:** accepted §4.2.2 head `97470e1b997e8fe16b206699936724fff8ccc0af`.
- **Exact head:** `fe09e95b0e6614f277850b7e4b8793f1facc74e0`; `integrated/mc-cat-model` is at the
  same head after a fast-forward integration.
- **Files / additions:** `LeftLiftedWeakFactorization.lean` and
  `RightLiftedWeakFactorization.lean`; **+94/−3**.
- **Description.** Proves `isAccessibleWFS_leftLifted` and `isAccessibleWFS_rightLifted` using the
  accepted chosen factorizations and accessibility of their actual middle composites. Existing
  projection accessibility, adjoints and endpoint-functor APIs are reused; no old top package or
  weaker WFS-only result is returned.
- **Quality pass:** Q1–Q5 covers both declarations and all hypotheses, with explicit counterexamples
  for the accessible-WFS premise and source local presentability, specific `declined` reasons for
  the adjoint directions, and spans 30 including documentation. See
  `checks/wfs-4.2.3/{REVIEW,QUALITY}.md`.
- **Verification status:** accepted locally and integrated. Independent exact-head **3,150-job**
  build, both source replays, general and `Type 0` consumers, both Q3 counterexample suites, two
  standard-only reports, native LocalAxioms **238/0**, focused module-system, and exact-base scoped
  lint **236 declarations/zero new findings**. No full verifier, external CI, push, PR, issue or
  comment was performed. The safety bundle was refreshed after acceptance and integration.


### `mc/accessible-induced` — accessible induced model structures 2026-12-28

- **Roadmap labels:** `Roadmap: ModelCategoryTheory`; ModelCategories §5.1.2 (GKR Corollary 2.7;
  HKRS Corollary 3.3.4).
- **Upstream base:** accepted WFS §4.2.3 head `fe09e95b0e6614f277850b7e4b8793f1facc74e0`.
- **Exact head:** `074ca4f3348c5b9b68238b868109830d94e4485d`; `integrated/mc-cat-model` is at the
  same head after a fast-forward integration.
- **Files / additions:** new `TauCeti/AlgebraicTopology/ModelCategory/AccessibleInduced.lean`;
  **+199/−0**.
- **Description.** Proves both exact accessible acyclicity equivalences with explicit
  `IsAccessibleModel` packages and inverse-image class equations. Uses `rightInduced`/`leftInduced`,
  accessible lifted WFS and `IsAccessibleModel.of_isAccessibleWFS`; MC5.1.1 is unchanged.
- **Quality pass:** Q1–Q5 covers all six declarations with per-hypothesis dispositions. Spans are at
  most 31 and lines at most 100 characters. See `checks/mc-5.1.2/{REVIEW,QUALITY}.md`.
- **Verification status:** accepted locally and integrated. Independent exact-head **3,156-job**
  build, source replay, general and concrete `Type 0` consumers, six standard-only reports, native
  LocalAxioms **6/0**, focused module-system, and exact-base scoped lint **6 declarations/zero new
  findings**. No full-library build, full verifier, external CI, push, PR, issue or comment was
  performed. The safety bundle was refreshed after acceptance and integration.
