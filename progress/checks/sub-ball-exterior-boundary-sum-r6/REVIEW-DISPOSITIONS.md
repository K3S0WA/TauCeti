# Review dispositions

## Primary thread `5092982163` (api-design)

1. **One-directional collar source/target APIs.**
   - Added `collarPiece_mem_collarChart_source_iff` with `@[simp]` and
     `mem_collarChart_target_iff`.
   - Deleted `collarDiffeomorph_symm_fst_mem_chartAt_target_of_mem_collarChart_target` and
     `exists_of_mem_collarChart_source`; no alias or duplicate one-way replacement remains.
   - Updated three target call sites, `collarChart_symm_mem_collarChart_source`,
     `exists_collarPiece_eq_offRangeChart_symm`, and
     `chartAt_homeomorph_of_mem_range`.
   - `CollarConsumers.lean` verifies both directions and bare `simp` in both source directions.
2. **Private ball-exterior `range_subset_interior`.**
   - Added public generic `IsLocalDiffeomorph.range_subset_interior` in
     `Boundary/Basic.lean`, after inspecting and using Mathlib's `preimage_interior`.
   - Removed the private wrapper and updated all five uses. `RangeInteriorConsumers.lean` checks
     the general API and nonidentity negation on `ℝ`.

## Primary thread `5092982169` (documentation)

1. Replaced “collar image” in `sideChartedSpaceOfCharts_chartAt`,
   `boundary_sideChartedSpaceOfCharts`, and `interior_sideChartedSpaceOfCharts` with the precise
   image/`D` statements.
2. Added the manifold, local-diffeomorphism, and `k ≤ ∞` hypotheses to the exterior manifold and
   inclusion documentation, and updated the sibling overview in `BallExterior.lean`.
3. Corrected `coe_collarPiece` prose to name both `p.1` and `p.2.val 0`; the displayed declaration
   formula and chart inverse were checked by `CollarConsumers.lean`.

## Additional whole-branch findings

1. Candidate 1's 63-line chart proof was split into 47- and 30-line declarations.
2. The public conjunction-valued collar and off-range specifications were split into four separate
   public equations. Shared proof details remain private; no conjunction-valued public spec and no
   compatibility alias remains.
3. Candidate 3's 107-character private-spec header was wrapped. Final scoped lint passed.
4. `collarChart_spec` is again identical to the private exact-base declaration and therefore does
   not appear in the final changed-declaration inventory.

## `review.py` lead dispositions

- **Public declarations not used elsewhere/on their own file only:** retained where they are the
  intended boundary/collar consumer API. The new iffs, generic range theorem, and separate
  projection lemmas are exercised by external ordinary-import consumers.
- **Private declarations:** retained only for ball-exterior/collar proof-specific encodings and
  intermediate chart/smoothness arguments. The general range theorem was moved out of this private
  layer as required.
- **Possible silent unfolding:** inspected. New code uses the public inverse/source/target lemmas;
  no hidden HEq or transport chain was introduced. Existing subtype/rfl closures compile under
  warnings as errors and are not used to justify a new statement by accidental unfolding.
- **Long steps:** the reported `hrange`, `hF`, and `key` steps all mention the declaration's direct
  subject (collar embedding, transition formula, and inclusion smoothness). They are not unrelated
  general facts requiring relocation. No declaration exceeds 50 lines after the chart split.
- **Repeated blocks:** these are the intended parallel collar/off-range cases and shared hypotheses,
  not duplicated general proofs. The four transition cases continue to share their existing helper
  lemmas.
- **Words in comments:** “target” is used in its chart/manifold sense, not as a roadmap status word.
  No process, coordination, or roadmap narrative was added.
- **Unscoped module-system messages:** caused solely by unrelated modules not built in the focused
  worktree. The five changed artifacts pass the standalone native focused check; no full-library
  build was run to mask the boundary requirement.

## External evidence limitations

The open-PR evidence consists of exact-name and statement-term PR-text searches plus inspection of
the relevant #70405/#70406 statements; it is not represented as a read of every unrelated PR diff.
The initial search-window exhaustion was respected: subsequent queries ran in batches of eight
with 65-second waits and all completed. Final local compilation, axiom, lint, and consumer results
are independent of that external search limitation.


## Judge rejection follow-up (`0a42e562c6f`)

1. **Unnecessary inclusion hypotheses.** `contMDiff_sphereBicollar` now accepts any target model
   with corners. `contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace` uses it directly with
   only `ContMDiff`, dropping the local-diffeomorphism argument and `hk`. The module and theorem
   documentation was separated from the stronger manifold-structure result.
   `SmoothnessConsumers.lean` checks both weaker signatures.
2. **Incomplete inherited-instance audit.** The Q3/Q4 report is now generated from elaborated
   declaration types for all 83 declarations, including private declarations recovered from the
   environment. It explicitly includes inherited `NormedAddCommGroup`, `TopologicalSpace`,
   `InnerProductSpace`, `Fact`, `T2Space`, `ChartedSpace`, `BoundarylessManifold`, `IsManifold`,
   `Nonempty`, and model/topology instances as applicable. No attribute is parsed as an instance.
   `DeclarationTypes.lean` and `elaborated-types.json` are replayed with warnings as errors.

## Final-audit rejection follow-up (same Lean HEAD `0a42e562c6f`)

1. **Stale statement-search vocabulary.** Re-ran full-Mathlib, current-tree, and exact-base
   `ContMDiff` searches for entries 10, 70, 78, and 82. Attached the completed final-HEAD open-PR
   `ContMDiff` query to each entry and removed entry 10's obsolete `IsLocalDiffeomorph` term.
   Commands and hits are in `statement-search-refresh.log`; the consolidated records are in
   `quality-searches.json` and `reuse-final-local.log`.
2. **Pretty-print binder omissions.** Replaced regex extraction with `Meta.forallTelescope` over
   each elaborated declaration type and `LocalDecl` metadata for every binder. The final audit has
   1,179 binders (364 instance), and explicitly lists `hφd` in entry 10, `hφi` and `x` in entry 18,
   and `u` in entry 19, together with all inherited instance types. The new
   `DeclarationTypes.lean` probe passed with `-DwarningAsError=true`; parsing assertions are in
   `parse-declaration-types.log`. No Lean source, branch, or commit was changed by this audit fix.

## Rule-30 long-proof audit rejection follow-up (unchanged HEAD `0a42e562c6f`)

**Finding.** `audit_reuse.py:keys_for` selected at most three fixed-vocabulary identifiers, so the
Q1/Q2 `checked` claims did not establish Rule 30's goal/individual-`have` coverage. The judge named
entry 28's `hv0`, `hqv`, `hqr`, `hformula`, `hvc`, `hpmap`, `hqmap`, and entry 22's many steps.

**Repair.** The new `subgoal_audit.py` does not use `keys_for` or a vocabulary. With a conservative
>5-line declaration-span rule it selects 64 declarations, reconciles all 88 source `have`
occurrences, and extracts their names, lines, explicit or inferred propositions, binders, and proof
terms. It creates 213 search items: 64 goals, 61 explicit propositions, and all 88 proof terms.
Every item is searched over full pinned Mathlib, current TauCeti, and exact-base TauCeti using its
complete whitespace-normalized source expression as a literal whitespace-flexible multiline PCRE2
query. The 513 unique domain queries have no result cap and record commands, exits, counts, and
complete hits. Rule 30 requires these full-text Mathlib/TauCeti searches; the separately required
open-PR declaration statement searches remain preserved.

**Machine coverage check.** `subgoal-validation.json` is PASS. Re-extraction equals the saved
inventory; searched goal IDs equal all 64 qualifying goal IDs; searched `have` IDs equal all 88
extracted qualifying IDs; both missing sets are empty. Every inferred `have` has a proof-term
search and every explicit `have` has separate proposition and proof-term searches. Entry 28 now
has all seven named regressions, including the full `collarChart`/`collarDiffeomorph` equation and
`injective_range` term. Entry 22 has all nine, including nested `hb`.

**Hit dispositions.** `subgoal-hit-review.md` inspects all five distinct Mathlib-hit expressions
and all nine distinct current/base foreign-hit expressions. They are generic finite-dimensional or
nontrivial typeclass goals, direct constructor/theorem reuse, unrelated bare pair/equality syntax,
or the same generic chart rewrite applied to different chart expressions. The latter already uses
the two canonical `OpenPartialHomeomorph` equations; no atlas-specific hit is an interchangeable
existing declaration. Same-file/base versions and the intentional range/non-range/collar-piece
chart cases are not duplicates. Consequently no Lean edit is justified by the completed search.

`QUALITY.md` now includes each qualifying goal and `have` with exact searched text and query IDs;
`REPORT.md`, `SELF-REVIEW.md`, and `final-style.log` record the coverage totals. The TauCeti diff
and clean committed HEAD are unchanged; no redundant build or external API batch was run.
