# TauCeti#70406 note-26 round-6 repair report

## Outcome

Finished on clean committed branch `pr/sub-ball-exterior-boundary-sum-r6` at
`0a42e562c6f458c644c0e61842e3a7853f954bce`, against exact upstream base
`66a97bea044698a243b69e14ccddb6eb0f52fe4e`. The final diff is TauCeti-only: five files,
+1100/−303. Its SHA-256 is `a3294042c768d1793b563489c89db2092a8e188cc36f67fec08036d141c9734b`.
The worktree is clean. No push, PR, issue, comment, publication, full-library build, or full
verifier was performed.

Both primary review threads, `5092982163` and `5092982169`, are implemented, including their
caller and documentation plans. No #70405 commit is an ancestor and no #70405 repair declaration
was imported.

## Changes

- Added `TauCeti.IsBicollar.collarPiece_mem_collarChart_source_iff` with `@[simp]`, and
  `TauCeti.IsBicollar.mem_collarChart_target_iff`, in `BicollarSide.lean:469` and `:459`.
- Deleted the superseded one-directional target theorem and existential source theorem. Migrated
  all three target uses and both source-elimination patterns. The boundary-sum representative now
  comes from `collarChart_symm_apply` and `OpenPartialHomeomorph.left_inv`.
- Added public `IsLocalDiffeomorph.range_subset_interior` in `Boundary/Basic.lean:122`, for any
  boundaryless source over a nontrivially normed field and any target model, with only `k ≠ 0`.
  The proof uses Mathlib's `IsLocalDiffeomorph.preimage_interior`; no compactness or `IsManifold`
  assumption was added. Deleted the private ball-exterior wrapper and moved all five callers to
  `hφd.range_subset_interior hk0`.
- Corrected the `coe_collarPiece` prose while retaining its already-correct post-merge formula
  `(collarPiece hC p : M) = b (p.1, p.2.val 0)`. Replaced all three false “collar image” texts,
  consistently named `D`, used “image of `f`”, and documented the local-diffeomorphism and
  `k ≤ ∞` hypotheses in `BoundarySum.lean` and the `BallExterior.lean` overview.
- Split the two public conjunction-valued specifications found by the whole-branch API review:
  `mem_collarChart_source_of_eq`, `collarChart_apply_zero_of_eq`,
  `mem_target_of_mem_offRangeChart_target`, and
  `coe_offRangeChart_symm_apply_of_mem_target`. Their shared proofs remain private. These are the
  canonical separate statements, not compatibility aliases.
- Generalized `TauCeti.contMDiff_sphereBicollar` to an arbitrary target model with corners.
  `contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace` now requires only
  `ContMDiff 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ`, with no local-diffeomorphism or `k ≤ ∞` assumption.
  `SmoothnessConsumers.lean` checks both weaker signatures directly.
- Split the boundary chart computation into the private, proof-specific
  `chartAt_homeomorph_of_mem_range_of_collarPiece` (47 lines) and the 30-line caller. No new
  collar-neighbourhood or gluing theorem was introduced.

## Verification

All Lean/Lake commands used the required wrapper and `TMPDIR` pointed at the project `.scratch`.
Every build was preceded by `df -h`; available space stayed at least 19 GiB. Exact commands and
outputs are in the named logs.

| Check | Result and evidence |
|---|---|
| Changed modules + actual direct importers | `lake build <24 modules> --wfail`: **pass**, 14,826 jobs; `focused-build-final.log`. |
| Changed source replay | Five source files replayed with `lake env lean -DwarningAsError=true`: **all pass**; `replay-*.log`. |
| External Lean files | `CoreFragments.lean`, `CollarConsumers.lean`, `RangeInteriorConsumers.lean`,
  `SmoothnessConsumers.lean`, `DeclarationNames.lean`, `DeclarationTypes.lean`, and
  `PublicAxioms.lean`: **all pass** with `-DwarningAsError=true`; `FocusedModuleSystem.lean`:
  **pass** with `-DwarningAsError=true --run`. |
| Consumer coverage | Bare `simp` in both source directions, both target directions, all collar-piece/chart equations, nonzero normal coordinate, generic range theorem, nonidentity negation on `ℝ`, and the
  arbitrary-target-model/inclusion smoothness API with no local-diffeomorphism or `hk` argument. |
| Exact-base scoped lint | `lake lint -- --base 66a97bea044698a243b69e14ccddb6eb0f52fe4e`: **pass**, 237 declarations, 15 documentation checks, 13 environment linters; `scoped-lint-final.log`. |
| Native LocalAxioms | Five changed modules, **245 declarations, 0 violations**; `local-test-final.log`. |
| Focused native module-system | Five compiled modules, all `isModule = true`; `focused-module-system.log`. |
| Public axiom report | **47 declarations**, only `propext`, `Classical.choice`, `Quot.sound`; `public-axioms.log`. |
| Whole-branch review tool | `review.py` at final HEAD with exact `TC_MAIN`, `ML_REPO`, and `ML_REV=HEAD`: no long proofs or missing docs; `review-final.log`. |
| Quality/style | 83 changed declarations (47 public, 36 private), 1,179 elaborated binders (364 instance) audited; Rule 30 covers **64/64 qualifying goals and 88/88 source `have`s** through 213 complete-expression items and 513 full-Mathlib/current/exact-base queries, with empty unsearched sets; maximum span 47, zero >50 spans, zero >100-character lines across all five sources and all eight external files, `git diff --check` clean; `final-style.log`, `subgoal-validation.json`. |
| Final Git state | Clean `pr/sub-ball-exterior-boundary-sum-r6` at `0a42e562c6f`; `final-git.log`. |

The unscoped `lake test` executable also runs the full-library module-system audit. That latter
phase reports missing `.olean` files for unrelated, intentionally unbuilt modules. It was not used
as a full-library build or as the focused module-system result. Its LocalAxioms phase passed, and
the standalone native `--run` check over exactly the five changed modules passed instead.

## Direct importers

The five changed modules are:

- `TauCeti.Geometry.Manifold.Boundary.BallExterior`
- `TauCeti.Geometry.Manifold.Boundary.BallExterior.BoundarySum`
- `TauCeti.Geometry.Manifold.Boundary.Basic`
- `TauCeti.Geometry.Manifold.Boundary.BicollarSide`
- `TauCeti.Geometry.Manifold.Boundary.Collar.Basic`

The 19 additional actual direct importers, recomputed from import lines, are:

- `TauCeti.Geometry.Manifold.LocallyFlat.TwoEuclideanOpens`
- `TauCeti.Geometry.Manifold.Projectivization.CylindricalEnd`
- `TauCeti.Geometry.Manifold.Boundary.Charts`
- `TauCeti.Geometry.Manifold.Boundary.InwardFlow`
- `TauCeti.Geometry.Manifold.Complex.ClosedUpperHalfPlane`
- `TauCeti.Geometry.Manifold.DifferentialForm.Support`
- `TauCeti.Geometry.Manifold.Flow.SectionFixedPoint`
- `TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic`
- `TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom`
- `TauCeti.Geometry.Manifold.MFDeriv.Parametric.FixedPoint`
- `TauCeti.Geometry.Manifold.Measure`
- `TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior`
- `TauCeti.Geometry.Manifold.Boundary.Collar.Chart`
- `TauCeti.Geometry.Manifold.Boundary.Collar.HalfSpace`
- `TauCeti.Geometry.Manifold.Boundary.Neat.Cylinder`
- `TauCeti.Geometry.Manifold.Instances.ClosedBall.Collar`
- `TauCeti.KnotTheory.Slice.ConnectedSum`
- `TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart`
- `TauCeti.Topology.Stratification.Orthant`

See `direct-importers.log` and `focused-targets.log` for the mapping and final target list.

## Audit artifacts

- `INTERFACE.md` and `reuse-initial.log`: pre-proof interface and initial reuse pass.
- `QUALITY.md`: declaration-specific Q1–Q5 for all 83 changed declarations, including proof-only
  edits and every explicit, implicit, and inherited instance binder. Q3 is explicitly `declined`
  where no checked counterexample is supplied; it is not marked “not run”. Final statement searches
  include `ContMDiff` for every current declaration whose signature uses it, notably entries 10,
  70, 78, and 82; entry 10 no longer carries the stale `IsLocalDiffeomorph` search term. Every
  qualifying entry now also lists its goal and each `have`, the exact complete expression searched,
  and its Mathlib/current/exact-base query IDs.
- `subgoal-inventory.json`, `subgoal-searches.json`, `subgoal-searches.log`, and
  `subgoal-validation.json`: exhaustive Rule-30 evidence. A conservative >5-line declaration-span
  rule selects 64 declarations. Extraction reconciles all 88 source `have` occurrences, including
  nested and inferred forms. The audit searches 64 goals, 61 explicit `have` propositions, and all
  88 proof terms (213 items), using each complete whitespace-normalized source expression as a
  literal whitespace-flexible multiline PCRE2 query. There is no fixed vocabulary, three-term cap,
  or hit cap. All 513 unique domain queries record command, exit code, hit-line count, and complete
  hits. Validation proves `searched_have_ids == extracted_have_ids`, one goal search per qualifying
  declaration, and empty unsearched sets. Entry 28 includes all seven named `have`s, the
  `collarChart`/`collarDiffeomorph` equation and `injective_range`; entry 22 includes all nine,
  including nested `hb`.
- `subgoal-hit-review.md`: dispositions for every distinct foreign-hit expression. The five
  Mathlib-hit expressions and nine current/base foreign-hit expressions are generic typeclass or
  constructor idioms, coincidental bare syntax, or direct reuse of canonical lemmas; none is an
  interchangeable collar/chart/ball-exterior declaration. No Lean change resulted.
- `SELF-REVIEW.md`: candidate rounds and all eleven whole-file review criteria.
- `REVIEW-DISPOSITIONS.md`: primary findings and review-tool lead dispositions.
- `DECLARATIONS.md` and `declaration-inventory.json`: exact-base diff-span inventory.
- `reuse-final-local.log` and `open-pr-searches.log`: current/base/Mathlib/open-PR searches.
  Initial open-PR rate-limit responses were handled by waiting 65 seconds between batches of eight;
  every missing query subsequently completed. These are PR-text searches, not a claim to have read
  every unrelated PR diff. Shared #70405 statements were separately compared in
  `pr70405-shared.log`.
- `DeclarationTypes.lean`, `parse_declaration_types.py`, and `elaborated-types.json`: elaborated
  types plus `Meta.forallTelescope` local-declaration metadata for all 83 declarations, including
  private declarations and every inherited instance. This supplies 1,179 binder records (364
  instance), including arrow binders omitted by pretty-print parsing such as `hφd`, `hφi`, `x`, and
  `u`. Q3/Q4 no longer relies on source-text or pretty-print binder inference, and attributes are
  not treated as instance binders. `statement-search-refresh.log` records the new final-statement
  Mathlib/current/exact-base searches and the completed open-PR query reused for them.
- `final-style.log`: source/consumer hashes and all final mechanical counts.

## Latest Rule-30 rejection follow-up

The remaining rejection was solely the fixed-vocabulary long-proof reuse audit. It is addressed at
the same clean committed HEAD `0a42e562c6f`: no TauCeti source, diff, or commit changed, so the
accepted focused build/lint/axiom/consumer evidence remains applicable and was not rerun merely for
report volume. The new extractor, searches, completeness validator, and hit dispositions replace
`audit_reuse.py:keys_for` for Rule 30 rather than expanding its vocabulary. `QUALITY.md` now marks
Q1/Q2 checked with machine-checked 64/64 goal and 88/88 `have` coverage; `final-style.log` records
the same counts and audit hashes.
