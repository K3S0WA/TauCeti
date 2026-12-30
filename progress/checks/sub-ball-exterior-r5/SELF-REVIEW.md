# Whole-branch self-review — TauCeti#70405 round 5

Final candidate: `94ef67eda34c23721c97b46e1e01e23f9c8a1119`
Base: `3b8e3a1a5e2eba91c26ce3194549ead045dc29af`
Working tree: clean, on `pr/sub-ball-exterior-r5`.

## Protocol and evidence

The pre-proof records `INTERFACE.md` and `reuse-initial.log` were completed before any Lean edit.
The review covered the entire PR diff, not only the four cited locations. Every whole changed file
was read during the semantic review, and `criterion-audit.log` then performed 66 exact-committed
whole-file reads: all six changed modules once for each criterion, in this order:

1. correctness;
2. reuse;
3. scope;
4. attribution;
5. public interface;
6. generality;
7. placement;
8. naming;
9. documentation;
10. proofs;
11. quality pass.

`review.py` was run with `TC_REPO` set to this worktree, `TC_MAIN` to the exact base,
`ML_REPO` to the pinned Mathlib and `ML_REV=HEAD`. Its `## Files` section was nonempty at every
candidate and contained exactly the six intended non-deleted target modules. Script output was
used as leads only. `target.diff`, `target-files.txt`, `target-stat.txt`, `final-audit.log`,
`declarations.tsv`, `signature-report.log`, `local-axioms.log`, `scoped-lint-final.log`,
`final-checks.log`, `importers.txt`, and `build-targets.txt` record the final mechanical evidence.

## Candidate history and repairs

### Candidate 1 — `615242ee7287d7aac41ecbc460408966d4cadc99`

Implemented all four primary findings: bundled radius-`r` ball diffeomorphism and its computation
rule; parallel membership and parameter API; general bicollar-side boundary diffeomorphism and
arbitrary-dimension closed-ball lemmas; and the requested documentation. Deleted the hand-built
`univBallToOpenBall` layer, its four plumbing lemmas, `LocalDiffeomorph/Ball.lean`, the private
conjunction bundle, and the two sphere-specific boundary helpers. Derived both whole-space and
bounded boundary diffeomorphisms from `IsBicollar.sideBoundaryDiffeomorph`.

`review-candidate-1.log` led to import cleanup, a repeated radial setup, and definitional-equality
cleanup. Scoped lint also found a 163-character line. These were repaired and the focused set was
rebuilt. The external membership test additionally showed that `abbrev` unfolding prevented the
new simp rules from firing, so the four image/exterior objects became unexposed `def`s with named
`_def` equations.

### Candidate 2 — `55a2d046b60d70fb0edced61c745957e873db1be`

Removed the three unused imports (`Ball.Opens` from the analysis module, the two obsolete local-
diffeomorphism imports), shortened the duplicated radial setup, and made the remaining `rfl`/id
steps explicit. `review-candidate-2.log` had no new unresolved defect. Semantic documentation
review then found two new-text issues: a unit-ball criterion was described only as a sphere
criterion, and the new side theorem said “smooth” rather than `C^k`.

### Candidate 3 — `51a7c7a1322fd966278adf13cedb87e1b7546400`

Corrected those two docstrings. Declaration-specific Q3 review found that
`nonempty_boundedBallExterior_ofOpens_ballOpens` did not need `1 < R`: every point in the embedded
open unit ball has norm below one, so a norm-two witness works for every radius.

### Candidate 4 — `d93f2c0efb238fd38d881767831ae6a8fe46bbd8`

Dropped that radius hypothesis and added an arbitrary-radius external consumer. The final scoped
lint at this stage found a 103-character doc line, which was wrapped. Q3 review also identified
that `contMDiff_boundedRadialBicollar` used only `0 < R`, not `1 < R`.

### Candidate 5 — `2268a6e16a34532634f14854a1d5993bbbba14db`

Wrapped the doc line and reran the exact-base lint successfully. Weakened the bounded radial
smoothness theorem to `0 < R`, updated its successor-charts caller with `zero_lt_one.trans hR`,
and added a consumer for the weaker signature.

### Candidate 6 — `94ef67eda34c23721c97b46e1e01e23f9c8a1119`

Final candidate. `review-candidate-6.log` has the intended six-file scope and no new unresolved
finding. The complete criterion pass found no further defect. No `sorry`, `native_decide`, new
axiom, `set_option`, `nolint`, `eqToHom`, HEq transport, placeholder, compatibility alias, or
library consumer/test file was introduced.

## Final dispositions by criterion

### 1. Correctness

Checked every changed declaration and the actual public signatures, including degenerate radius
cases and the two inverse directions. The bundled ball map computes as `univBall 0 r`; the general
side map has forward component `(invFunOn b univ x).1`, inverse the zero-slice inclusion, and
satisfies both inverse laws. No mis-formalization or vacuous statement was found.

### 2. Reuse

`reuse-initial.log` and `reuse-final.log` record name and statement searches over full Mathlib and
TauCeti, private declarations, the exact base and related open PR refs. The radius map reuses
`unitBallDiffeomorph`, `Diffeomorph.smulAdd` and `Diffeomorph.subtype`; bundled fields provide
surjectivity, open embedding and local diffeomorphism. Norm/sphere facts are stated on `univBall`.
Both exterior boundary maps are specializations of the one general side construction. No duplicate
wrapper or `∧` bundle remains.

### 3. Scope

All work is the single ball-exterior repair topic. No other roadmap row, MC section, GT3.2.14,
§3.3, Roadmap#285, collar-neighbourhood theorem or gluing theorem was started. There was no push,
PR, issue, comment, external CI claim or publication. The two modest generalizations (arbitrary-
radius nonemptiness and `0 < R` smoothness) are local to this repair.

### 4. Attribution

Existing Lee, Brown and Rolfsen references remain in the appropriate files. The new code directly
uses the named Mathlib/TauCeti APIs rather than adapting an uncredited proof. No additional formal
or informal source was copied, and no roadmap/status attribution was put in permanent docs.

### 5. Public interface

Added all three missing membership lemmas, `unitBallParameter_def`, public
`unitBallParameter_sq_mul`, the ball computation rule, both general side computation rules and the
bounded-exterior boundary API. Image/exterior bodies are hidden behind `_def` equations; their
membership rules are the simp-normal form. Ordinary-import external consumers exercise every new
API family, including bare `simp` for computation and membership.

### 6. Generality

The side theorem uses only its actual side, manifold and local-diffeomorphism hypotheses; no T2,
finite-dimension or `k ≤ ∞` assumption was added there. `Nonempty N` is used by `invFunOn`, not
silently hidden. Closed-ball range and compactness lemmas now hold for every `n`. The bounded
boundary diffeomorphism stays in the canonical successor-indexed radial section, avoiding dependent
transport. Unnecessary radius hypotheses were dropped or weakened, and remaining structural
hypotheses are explicitly marked `declined` in Q3 rather than claimed minimal.

### 7. Placement and imports

The analysis module no longer imports manifold material or `Ball.Opens`. The general construction
is in `Boundary/BicollarSide.lean`; the arbitrary-dimension lemmas are in `Images`; the hand-built
local-diffeomorphism module is absent. Imports removed during the review were rebuilt along with
all 74 changed-module/direct-importer targets. The deleted module has no remaining importer.

### 8. Naming

Names follow their left sides: `ballDiffeomorph`, `coe_ballDiffeomorph_apply`,
`sideBoundaryDiffeomorph`, `coe_sideBoundaryDiffeomorph_symm_apply`,
`apply_sideBoundaryDiffeomorph`, `norm_univBall*`, `univBall_image_sphere`, the parallel `mem_*_iff`
rules and the `_def` equations. No name mentions the deleted map or the old `_aux` parameter lemma.

### 9. Documentation

The radial embedding now undoes the forward map in the documented direction. The charted-space
docstring distinguishes collar charts on the embedded sphere from ambient charts elsewhere. The
bounded module explains its connected-sum purpose, contrasts its bounded source with
`ballExterior`, and lists charted, manifold, boundary, interior, subtype-inclusion and boundary-
diffeomorphism results. New text says `C^k` where appropriate and has no roadmap/status language.
Unrelated existing docstrings were left unchanged as required.

### 10. Proofs

Proofs use named API lemmas and bundled fields rather than hand plumbing. The new general side
helper takes its radial witness as an argument instead of restating an existential with
`Classical.choose`. Repeated radial setup and flagged definitional steps were reduced or documented.
Final counts: 68 changed declarations, maximum declaration span 38, zero spans over 50, and zero
lines over 100 characters. `git diff --check` is clean.

### 11. Quality pass

`QUALITY.md` has declaration-specific Q1–Q5 for all 57 public and 11 private declarations, with
statement-level searches, checked counterexamples and explicit `declined` items. All 57 public
signatures were recomputed, and all 57 native `#print axioms` reports contain exactly
`[propext, Classical.choice, Quot.sound]`. The stock `axioms` executable was also attempted, but its
importer requires the absent root `TauCeti.olean`; it was not allowed to trigger a full-library
build. The successful native report is `local-axioms.log`.

Final focused evidence: all 74 build targets pass with `--wfail` (23,662 jobs), exact-base scoped
lint passes (341 declarations, 13 environment linters), all six changed modules pass the scoped
module-system audit, all three external consumers and signature/axiom replays pass with
`-DwarningAsError=true`, and `git diff --check` is clean. No full-library build or full verifier was
run.
