# Repair report: TauCeti#70398 (Direction A)

## Exact revision and scope

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-sub-projective-spans-r1`
- New branch: `pr/sub-projective-spans-r1`
- Repair head: `908d6428e525387a6439adece49f2a72310682c4`
- Commit subject: `fix: refine projective diagram model structures`
- Sole parent: allocated merged base `98f0f83024d6a36460a2eac5121180ab3f15aa0b`
- Exact upstream: `8595e2c236b64191c0b6e0b6f8cb527b70c54db9` (also the merge base)
- Immutable original branch remains `8eb159db4aa3ea2392dbb8847a31727a6e5e51af`; `tauceti/main` remains the exact upstream above.
- Worktree is clean. No push, PR edit, issue, comment, or other ref update was made.

Changed files (line counts):

1. `TauCeti/CategoryTheory/MorphismProperty/FunctorCategory.lean` (73, new)
2. `TauCeti/AlgebraicTopology/ModelCategory/Projective/Arrow.lean` (485)
3. `TauCeti/AlgebraicTopology/ModelCategory/Projective/Span.lean` (497)
4. `TauCeti/AlgebraicTopology/ModelCategory/Projective/Square.lean` (162)

No file has a line over 100 columns or a declaration/proof block over 45 lines. No `sorry`, new axiom, `native_decide`, `set_option`, library Consumer/Checks/Examples file, anonymous example, collar, or gluing content was added.

## Review findings applied

1. Added the new `CategoryTheory.MorphismProperty.FunctorCategory` module with exactly the five `W.arrow` and four `W.functorCategory J` closure instances. Removed Arrow's unused Mathlib `MorphismProperty.FunctorCategory` import; Span imports it for the levelwise retract instance actually used by its WFS proofs.
2. Deleted `CommutativeSquare` and `ModelCategory.square`. Defined the three classes on Mathlib `Square C` by inverse images along `Square.arrowArrowEquivalence`, and used `ModelCategory.transport`. Weak equivalence/fibration use `φ.τ₁`, `φ.τ₂`, `φ.τ₃`, `φ.τ₄`. Added cofibration and normalized cofibrant-square criteria.
3. Introduced general `legArrow f φ`, `legArrowFunctor f`, general lifting/factorization/initial-object helpers and the general `inl_arrowLatchingMap_legArrow`; the span API specializes these to `fst` and `snd`. Single-use lifting, factorization and initial-data helpers are private.
4. `trivialCofibrations_span_eq_spanLatching` rewrites both legs using the arrow theorem. `hasLiftingProperty_of_arrowLatching` calls `ArrowLatchingData.exists_lift`; `arrowLatching_iff` specializes `arrowLatching_iff_data`; latching objects use `pushout.map` and its identity/composition laws; initial maps use `isIso_of_isInitial`.
5. Renamed to `arrowLatching`/`spanLatching` in `CategoryTheory.MorphismProperty`, with `inl_`/`inr_` names, `ArrowLatchingData.ofHasPushout`, and corresponding `eq_arrowLatching`/`eq_spanLatching` characterization names. Added unconditional membership restatements.
6. All diagram `CategoryWith*` and model-category instances are scoped under `HomotopicalAlgebra.Projective`. The model instances are named `modelCategoryArrow`, `modelCategorySpan`, `modelCategorySquare`, so one `open scoped HomotopicalAlgebra.Projective` activates recursive arrow/square inference.
7. Weak factorization instances require only `[HasPushouts C] [HasFactorization I J]`; private common constructions also feed the unchanged strengthened factorization APIs. Weak-equivalence/fibration results use only their respective classes. Initial leg data and its characterization require only `[HasInitial C]` (plus `RespectsIso` for the latter).
8. Added `isCofibrant_arrow_iff`, `cofibration_arrow_right`, `cofibration_span_app`, and square criteria. Main characterizations are simp lemmas; cofibrancy criteria use `simp high` to preserve normal forms and pass `simpNF`. Sections are plain `public section`; only the two functors needing generated obj/map projection theorems are exposed.
9. Corrected the span documentation, documented the main characterizations and lifting APIs, cited Cisinski Proposition 2.3.11/2.3.12 and Remark 2.3.24 in the appropriate modules, and reduced the two remaining `change` steps to explicitly commented projection reductions.

## Checks on the exact repair head

All commands used `repo/.skill/tauceti-contribute/scripts/tauceti.py --repo ABSOLUTE_WORKTREE` for Lake/Lean. Disk was checked before each build/replay; displayed free space stayed between 19 and 16 GiB, never below 10 GiB.

- Changed-module build: `lake build` on all four modules with `--wfail` — PASS, 2224 jobs (`evidence/build.log`).
- Independent source replay: `lake env lean -DwarningAsError=true ABSOLUTE_SOURCE` on each of the four files — PASS (`evidence/replays.log`).
- Exact-base scoped lint: `lake lint -- --base 8595e2c236b64191c0b6e0b6f8cb527b70c54db9 --modules evidence/modules.txt` — PASS. Import/source/header/dot-notation/documentation and all 13 environment linters checked 220 declarations (`evidence/lint.log`).
- Native axiom phase: `local-checks.sh axioms` with the exact base and four-module list — PASS, 220 declarations, zero violations (`evidence/axioms.log`).
- Module-system phase: `module-system --scoped` with the same list — PASS for all four (`evidence/module-system.log`).
- Ordinary-import downstream replays with `-DwarningAsError=true` — PASS. They confirm one-scope model inference, the public criteria, and standard axioms only (`evidence/ordinary-*.lean`, `evidence/consumer-*.log`).
- A no-model consumer independently synthesizes both factorization instances with only pushouts/base factorization and each weak-equivalence/fibration structure with only its relevant class (`evidence/minimal-factorization.lean`, `evidence/minimal.log`).
- `git diff --check` and final status/ref checks — PASS.

No whole-library build or whole-library test was run. An initial unscoped test passed native axioms but then reported unrelated missing whole-library `.olean` files; the required axiom and module-system phases were therefore rerun with the explicit four-module scope. The driver's combined `test --scoped` option is unsupported, so those phases were invoked separately.

## Q1–Q5 evidence

- **Q1 Mathlib duplicates: checked.** Searched the pinned Mathlib source for `arrowLatching`, `spanLatching`, the new cofibration/cofibrancy criteria, `legArrowFunctor`, `modelCategorySquare`, and the nine closure statements; no matching or more general declaration was found. Existing APIs reused include `Square.arrowArrowEquivalence`, `ModelCategory.transport`, `pushout.map`, `isIso_of_isInitial`, and `ArrowLatchingData.exists_lift` within the repair.
- **Q2 Tau Ceti duplicates, on main and in open PRs: checked.** Exact-name searches against upstream `8595e2c236b` returned zero for all new public names. GitHub open-PR searches for `arrowLatching` and `spanLatching` returned only #70398 itself. The broader `projective model structure` search returned #70398 plus #59134, #59133 and #59127; those concern simplicial orbit/spectrum constructions, not these arrow/span/square APIs.
- **Q3 Hypotheses: changed.** Removed the reviewed unnecessary `ModelCategory`, cobase-change and composition assumptions from weak helpers/instances. The no-model consumer verifies the minimal signatures directly. Full model structure remains only where the projective WFS/model statements need it; the strengthened factorization retains closure assumptions for its additional levelwise conclusion. No claim of a new counterexample audit beyond these reviewed weakenings is made.
- **Q4 Section variables: checked.** Reopened namespaces declare their own category variables; the warning-fatal build and all 13 environment linters report no unused section/instance binder. `#check @...` downstream output records the effective hypotheses.
- **Q5 Proofs of at most 50 lines: checked.** A declaration-block scan found no block over 45 lines; general-leg refactor and private common factorization constructors removed the duplicated longer proofs.
