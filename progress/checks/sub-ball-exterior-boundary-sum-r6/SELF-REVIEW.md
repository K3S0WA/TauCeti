# Whole-branch self-review

Final candidate: `0a42e562c6f458c644c0e61842e3a7853f954bce`.
Exact base: `66a97bea044698a243b69e14ccddb6eb0f52fe4e`.

## Candidate rounds

Each committed candidate was checked with `review.py`, then reviewed against the whole changed-file
set in the required criterion order. A repair restarted the pass.

| Candidate | Finding and disposition |
|---|---|
| `f4659871edf` | Initial collar/API/documentation repair built. `review.py` found the 63-line `chartAt_homeomorph_of_mem_range`; split it. |
| `2cf3d13b833` | Split proof spans 47 and 30 lines; focused build, consumers, scoped lint, LocalAxioms and public axioms passed. Whole-branch API review then found two public conjunction-valued specs; separated them. |
| `ecfcbafbfd5` | Four separate public projections compiled and `review.py` passed. Scoped lint found one 107-character private-spec header; wrapped it and restarted. |
| `58cc4444a19` | Scoped lint, focused build, LocalAxioms, focused module-system, public axioms, direct replay, inventory and `review.py` passed. Independent judge then identified the unnecessary inclusion hypotheses and incomplete inherited-instance audit. |
| `0a42e562c6f` | Generalized the bicollar/inclusion smoothness API and rebuilt Q3/Q4 from elaborated types for all 83 declarations, including private ones. Final build, lint, all 13 replay commands, axiom, style and review checks pass with no unresolved defect. |

## Criteria, in required order

### 1. Correctness

Read all five changed files and compared statements with their definitions and callers. The collar
source/target iffs have the intended quantifiers and directions. The generic range theorem has a
boundaryless source, not a collar-specific or compactness hypothesis. The four public projections
preserve the two original specifications without conjunction-valued public APIs. External consumers
check both iff directions and nonidentity examples. The bicollar is smooth at an arbitrary target
model, and the exterior inclusion needs only `ContMDiff` with no local-diffeomorphism or `hk`
assumption. No semantic defect remains.

### 2. Reuse

Performed name and statement/proof-term searches over full current Mathlib and Tau Ceti, the exact
base, and open-PR text for every one of the 83 changed declarations. After the smoothness
generalization, refreshed the `ContMDiff` statement searches for entries 10, 70, 78, and 82 and
removed entry 10's stale `IsLocalDiffeomorph` term. Inspected
`IsLocalDiffeomorph.preimage_interior` and reused it. Collar representatives use the existing
`collarChart_symm_apply`; no duplicate one-way collar source/target lemma survives. Private shared
specs are used only to avoid duplicating proofs, not as a compatibility surface.

The Rule-30 pass is separately exhaustive rather than vocabulary-based. A conservative >5-line
span rule selects 64 declarations. The extractor reconciles all 88 source `have` occurrences,
including nested/anonymous/inferred forms. It searches every qualifying goal, every explicit
`have` proposition, and every `have` proof term: 213 complete-expression items and 513 unique
full-Mathlib/current/exact-base queries. The machine validator proves 64/64 goals and 88/88
`have`s searched, with no missing IDs. This includes entry 28's seven `have`s and entry 22's nine,
with `hformula` and `hvc` explicitly covered. Every distinct foreign-hit expression was then
reviewed in `subgoal-hit-review.md`: the hits are generic canonical idioms, unrelated bare syntax,
or same-file/base versions, not interchangeable declarations. Searches and hits are in
`reuse-initial.log`, `reuse-final-local.log`, `open-pr-searches.log`, and
`subgoal-searches.log`.

### 3. Scope

The work remains one ball-exterior/collar API repair. The only added changed file is the existing
general `Boundary/Basic.lean`, required for the generic theorem. No well-order, GT, AL,
collar-neighbourhood, gluing, GT3.2.14, §3.3, or roadmap #285 work appears. No pins, scripts,
`.github`, lakefile, or coordinator records changed. #70405 is not an ancestor and its unique work
is absent.

### 4. Attribution

Existing Brown, Lee, Hirsch, Rolfsen, and source-file references were preserved. The new generic
proof explicitly names the Mathlib `preimage_interior` API in the module discussion and quality
record. No copied external formalization or new central informal source was introduced. No #70405
content was copied.

### 5. Public interface

The required source iff is simp-tagged; the target iff is not given an unrequested attribute. Both
are bidirectional and the old one-way declarations are deleted. The generic range theorem is public
with dot notation. Conjunction-valued public specs were replaced by separate statements; shared
proofs are private. No compatibility alias, deprecated shim, or duplicate one-way declaration
remains. Bare-simp and ordinary-import consumers passed.

### 6. Generality

`range_subset_interior` works over any nontrivially normed field, arbitrary source/target models,
and any boundaryless source, requiring only `k ≠ 0`. It adds no `IsManifold`, compactness,
finite-dimensional, Hausdorff, or target-boundaryless assumption. The collar iffs add no smoothness
or nonemptiness hypotheses. `contMDiff_sphereBicollar` works at an arbitrary target model, and the
exterior inclusion uses that weakest `ContMDiff` hypothesis directly. No speculative new theorem
family was added.

### 7. Placement

The generic range theorem is in `Boundary/Basic.lean`; collar characterizations and projections are
in `BicollarSide.lean`; the proof-specific 47-line chart helper is private in `BoundarySum.lean`.
No import was added or broadened, and direct importers were recomputed rather than guessed.

### 8. Naming

The two requested names are exact. Projection names describe their conclusions; `_of_eq` is used
only for an actual equality argument. The target/off-range names retain the existing object
terminology. No declaration name overstates an implication as an iff or an inequality as equality.

### 9. Documentation

The collar-piece doc now includes both the `N` point and normal coordinate. “Collar image” was
removed from all three affected texts. `D` is used consistently, “image of `f`” replaces the
misleading range prose, and the local-diffeomorphism and `k ≤ ∞` assumptions appear in the module
and theorem documentation. The generic range doc says “image of `f`”. All public declarations pass
the documentation lint.

### 10. Proofs

The 63-line chart proof was split into 47- and 30-line declarations. All 83 changed declaration
spans are at most 47 lines. There is no `sorry`, `native_decide`, new axiom, `set_option`, `nolint`,
HEq/transport workaround, or library consumer file. All changed sources and every external Lean
file replayed with warnings as errors; the focused checker ran with `--run`.

### 11. Quality pass

The exact-base diff inventory contains 83 declarations, including four body-only edits and the
visibility changes. An environment probe supplies every elaborated type and uses
`Meta.forallTelescope` to report all 1,179 local-declaration binders, including 364 instance
binders. Thus inherited section topology/chart instances and explicit arrow arguments are covered,
and `simp` cannot be misclassified as an instance. `QUALITY.md` gives each declaration's elaborated
type, including every inherited instance and private declaration, with named and instance binders,
Q1/Q2 searches, explicit Q3 `declined` disposition where no checked counterexample is supplied, Q4
section-variable check, and recomputed Q5 span. Each qualifying declaration additionally reports
its extracted/searched goal and `have` counts and maps every complete proposition/proof term to its
actual query IDs. `subgoal-validation.json` independently reconciles all 88 source `have`s and
proves empty unsearched-goal/`have` sets. All eight external files are included in the line and
proof-span checks. Final counts: 245 LocalAxioms declarations with zero violations, 47 public
axiom reports with only the standard axioms, 237 scoped-lint declarations with no findings, 64/64
Rule-30 goals and 88/88 `have`s searched, zero long lines, and zero spans over 50.

## Final disposition

The earlier final-audit rejections were report-only. At the same committed Lean HEAD, the affected
`ContMDiff` searches were run and attached to entries 10, 70, 78, and 82, and the binder audit was
regenerated from Lean local declarations rather than pretty-print parsing. The revised probe
passed with warnings as errors.

The latest rejection identified the remaining fixed-vocabulary Rule-30 gap. The replacement audit
extracts every source `have`, searches complete goal/proposition/proof-term expressions, and
validates exact ID coverage. It establishes 64/64 qualifying goals and 88/88 `have`s searched,
with explicit regressions for entries 28 and 22 and a disposition for every distinct foreign-hit
expression. No TauCeti source or commit changed in any of these audit fixes, so the existing
focused verification remains valid and was not repeated for report volume.

No unresolved defect remains in the final whole-branch pass. `REVIEW-DISPOSITIONS.md` records the
primary findings and the non-blocking leads from the review tool, including why intentional public
API declarations and private, proof-specific helpers stay.
