# TauCeti#70405 round-4 quality-pass delta

Branch `pr/sub-ball-exterior-r4`; exact head `560981e9a53ad98869f21aa9364673ce2fdfa49c`.
Merged base `30634b9e6b4e80daad594075a38d2149f9b7f730`; upstream main
`b6b2d08d64b6f2d9b41875c56f4695859492ee98`.

This covers every current declaration whose statement, proof, visibility, name, or documentation
changed in round 4, including private declarations. The removed declarations are
`openBall`, `coe_openBall`, `mem_openBall`, `openBall_zero_one`, `isOpenEmbedding_bounded`,
`norm_univBallToOpenBall_exp_unitBallParameter_smul`, and
`time_nonneg_iff_one_le_norm_univBallToOpenBall`.

## Q2

Q2: checked — exact-name and statement searches were made in the merged TauCeti worktree, the
upstream-main and PR-head versions, and the pinned Mathlib package. The searched names are the
left column below; the second column records the statement/formula searched for each one. The
searches also covered `isOpenEmbedding`, `IsLocalDiffeomorph.isOpenMap`, `openBall`, `ballOpens`,
`univBall`, radial norm/time comparisons, the unit-sphere image, and the Euclidean exterior
identity. The only pre-existing open-ball bundle for this use is the retained `ballOpens`; the
only general openness step is the existing local-diffeomorphism/open-map API. No stale use of a
removed name remains in TauCeti. The unrelated private `ballOpens` in the PDE directory is in a
different namespace and is not a duplicate of `TauCeti.ballOpens`.

## Q3

Q3: checked — every explicit hypothesis and instance in the left column was reviewed. A `C-*`
entry is a checked counterexample to deleting the cited hypothesis. A `D-*` entry is explicitly
`declined`; no minimality counterexample is claimed for that entry. Structural parameters needed
to form a displayed object are identified as such rather than called mathematically necessary.

### Checked counterexamples

* **C-r0:** with `E = ℝ` and `r = 0`, `ballOpens ℝ 0` is empty but the domain `ℝ` is nonempty. Thus
  `0 < r` is needed to form the stated radial map; this also covers formulas and local
  differentiability stated through that map.
* **C-common:** at `R = 1`, the conjunct `0 < R ^ 2 - 1` in
  `norm_univBallToOpenBall_common` is `0 < 0`, which is false.
* **C-lt:** at `R = 1`, `x = 0`, the left side of `norm_univBallToOpenBall_lt_one_iff` is
  `0 < 1` (true), while the right side is `0 < 0` (false).
* **C-eq:** at `R = 1`, `x = 0`, the left side of `norm_univBallToOpenBall_eq_one_iff` is
  `0 = 1` (false), while the right side is `0 = 0` (true).
* **C-sphere:** at `R = 1` in `E = ℝ`, `unitBallParameter R = 0`; the source image is `{0}`.
  Every point of `ballOpens ℝ 1` has norm `< 1`, so the target unit-sphere preimage is empty.
* **C-range:** at `R = 1` in one-dimensional Euclidean space, the parameter is zero and the radial
  range collapses to `{0}`. The source open unit ball has no unit-sphere points, so the embedded
  unit sphere is empty. The range identity, bicollar property, and radial local diffeomorphism
  fail while the other Euclidean/manifold hypotheses remain in place.
* **C-exp:** at `R = 1`, `t = 0`, `u = 1 ∈ sphere (0 : ℝ) 1`, the new private equivalence has
  left side `0 < 1` (true) and right side `0 < 0` (false).
* **C-preimage:** with the same numbers in `preimage_boundedRadialBicollar`, the pair is outside
  the left preimage because the radial value is `0`, but `0 ∈ Ici 0`; the two sets differ.
* **C-subset:** at `R = 1/2`, `1 ∈ closedBall (0 : ℝ) 1` but `1 ∉ ball 0 R`; the inclusion used
  to state `imageClosedUnitBall_eq_range` cannot be formed.
* **C-compact:** at `R = 1` in `ℝ`, `imageClosedUnitBall` for the Euclidean inclusion is the open
  unit ball, which is not compact.
* **C-open:** at `R = 1` in `ℝ`, the set in `isOpen_boundedBallExterior_sdiff` is the complement
  of the open unit ball, which is not open; the Hausdorff and smoothness hypotheses still hold.
* **C-witness:** at `R = 1/2`, `n = 1`, arbitrary `k`, the left side of
  `boundedBallExterior_ofOpens_ballOpens` is `(ball 0 (1/2))ᶜ`, not `(ball 0 1)ᶜ`.
* **C-dim0:** in dimension zero, Euclidean space is a singleton and its bounded exterior is empty,
  so the nonemptiness conclusion fails even with `R = 2` and `k = 0`. Thus the successor dimension
  is necessary for the displayed witness.
* **C-hd:** the smooth linear embedding `x ↦ (x, 0)` from `ℝ` to `ℝ²` satisfies the other manifold
  and smoothness hypotheses but is not open. Hence equal finite rank cannot be deleted from
  `SmoothEmbedding.isOpenEmbedding`.

### Declined entries

* **D-type:** the normed/topological/charted structures are those needed to state the bundled
  embedding or set; no additional mathematical hypothesis is present, and no independent
  minimality example was constructed.
* **D-man:** `ChartedSpace`, `IsManifold`, `BoundarylessManifold`, and finite-dimensionality are
  retained exactly for the equal-dimension local-diffeomorphism/manifold API; no independent
  counterexample was constructed for these instances.
* **D-smooth:** `InnerProductSpace ℝ E` is retained for the radial inverse-derivative calculus;
  generalization to an arbitrary normed space is not claimed.
* **D-C1:** `1 ≤ k` is retained for the inverse-function/local-diffeomorphism step; no `C⁰`
  counterexample is asserted.
* **D-k∞:** `k ≤ ∞` is retained because the invoked manifold API is stated through `∞`; no
  analytic-smoothness counterexample is asserted.
* **D-T2:** `T2Space` is used to turn the compact embedded closed ball into a closed set; no
  non-Hausdorff counterexample was constructed.
* **D-proper:** `ProperSpace E` is used for compactness of the closed source ball; no independent
  counterexample was constructed.
* **D-radius:** the positive source radius and open-embedding argument are retained verbatim in
  the privacy-only restoration of the main-file helper; this round does not claim a more general
  radius criterion.
* **D-chart:** the radius, smoothness, dimension, and manifold arguments are required inputs to
  the displayed `letI := boundedBallExteriorChartedSpace ...` construction (or its private successor
  version). Removing them would change that construction, so their independent minimization is
  declined. `NeZero (m + 1)` on the private comparison lemma is kept explicit to match the public
  constructor; ordinary successor inference is not hidden.
* **D-witness:** `1 < R` on the nonempty Euclidean corollary is retained for its proof through the
  exterior identity; independent removal is declined rather than supported by a false
  counterexample. The successor-dimension hypothesis itself has **C-dim0** above.

## Q5

Q5: checked — spans were recounted on the exact head from the declaration keyword through the end
of its proof (the docstring is not used to pad or reduce this count). All 46 spans are at most 22
lines, below the limit of 50. Every line in all six round-4 files is at most 100 Unicode
characters; `git diff --check` also passes. Removed declarations have no span on the new head.

## Declaration-by-declaration Q2/Q3/Q5 table

| Declaration | Q2 statement/formula searched | Q3 audit | Q5 span |
|---|---|---|---:|
| `univBallToOpenBall` | radial parametrization valued in `ballOpens E r` | C-r0; D-type | 6 |
| `coe_univBallToOpenBall` | coercion equals `OpenPartialHomeomorph.univBall 0 r x` | C-r0; D-type | 3 |
| `surjective_univBallToOpenBall` | surjectivity onto the open-ball subtype | C-r0; D-type | 9 |
| `isEmbedding_univBallToOpenBall` | topological embedding of the radial parametrization | C-r0; D-type | 7 |
| `isOpenEmbedding_univBallToOpenBall` | open embedding onto `ballOpens` | C-r0; D-type | 4 |
| `unitBallParameter` | `(√(R² - 1))⁻¹`, zero for `|R| ≤ 1` | checked: total definition, no hypotheses | 1 |
| `norm_coe_univBallToOpenBall` | radial norm `R * ‖x‖ / √(1 + ‖x‖²)` | C-r0; D-type | 9 |
| `norm_univBallToOpenBall_common` | common positivity and norm identity | C-common; D-type | 9 |
| `norm_univBallToOpenBall_lt_one_iff` | unit-ball norm iff `‖x‖ < unitBallParameter R` | C-lt; D-type | 16 |
| `norm_univBallToOpenBall_eq_one_iff` | unit-sphere norm iff equality with the parameter | C-eq; D-type | 15 |
| `univBallToOpenBall_image_sphere` | parameter sphere maps to the unit sphere | C-sphere; D-type | 16 |
| `SmoothEmbedding.isOpenEmbedding` | equal-finrank smooth embedding is an open embedding | C-hd; `1 ≤ n`: D-C1; D-man | 4 |
| `isLocalDiffeomorph_univBallToOpenBall` | radial parametrization is a local diffeomorphism | C-r0; D-smooth | 19 |
| `isOpen_ballExterior_sdiff_range` | exterior minus its radial sphere is open | D-proper; D-T2; D-radius | 5 |
| `mem_unitBallOpens_iff_mem_ball` | open-set membership iff metric-ball membership | D-type | 2 |
| `imageOpenUnitBall` | embedded source points of norm `< 1` | D-type | 3 |
| `imageUnitSphere` | embedded source points of norm `= 1` | D-type | 3 |
| `imageClosedUnitBall` | embedded source points of norm `≤ 1` | D-type | 3 |
| `boundedBallExterior` | complement of the embedded open unit ball | D-type | 3 |
| `mem_imageOpenUnitBall_iff` | membership in the embedded ball iff source norm `< 1` | D-type | 5 |
| `boundedBallExterior_sdiff_imageUnitSphere` | removing the sphere gives the closed-ball complement | D-type | 5 |
| `boundedRadialBicollar` | radial map with scalar `unitBallParameter R * exp t` | C-r0; D-type | 5 |
| `boundedRadialZeroSlice` | radial zero slice | C-r0; D-type | 4 |
| `range_boundedRadialZeroSlice` | zero-slice range equals the embedded unit sphere | C-range; D-type | 9 |
| `isBicollar_boundedRadialBicollar` | bounded radial map is a bicollar | C-range; D-C1; D-man | 8 |
| `boundedRadialBicollar_apply` | evaluation at `(u,t)` | C-r0; D-type | 11 |
| private `norm_univBallToOpenBall_exp_unitBallParameter_smul_lt_one_iff` | radial norm `< 1` iff `t < 0` on the unit sphere | C-exp; D-type | 10 |
| `preimage_boundedRadialBicollar` | exterior preimage is `univ ×ˢ Ici 0` | C-preimage; D-type | 9 |
| `imageClosedUnitBall_eq_range` | embedded closed ball as a restricted range | C-subset; D-type | 6 |
| `isCompact_imageClosedUnitBall` | compactness of the embedded closed ball | C-compact; D-type | 5 |
| `isOpen_boundedBallExterior_sdiff` | bounded exterior minus zero slice is open | C-open; D-T2; D-type | 5 |
| `isLocalDiffeomorph_boundedRadialBicollar` | bounded radial map is a local diffeomorphism | C-range; D-C1; D-k∞; D-man | 19 |
| `contMDiff_boundedRadialBicollar` | bounded radial map is `C^k` | C-r0; D-k∞; D-man | 14 |
| private `boundedBallExteriorSuccChartedSpace` | successor-dimensional radial atlas | D-chart | 5 |
| private `boundary_boundedBallExteriorSuccChartedSpace` | successor-atlas boundary is the embedded sphere | D-chart | 8 |
| private `interior_boundedBallExteriorSuccChartedSpace` | successor-atlas interior avoids the closed ball | D-chart | 11 |
| private `isManifold_boundedBallExteriorSuccChartedSpace` | successor atlas gives a `C^k` manifold | D-chart; D-k∞ | 11 |
| private `contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace` | successor-atlas inclusion is `C^k` | D-chart; D-k∞ | 12 |
| `boundedBallExterior_ofOpens_ballOpens` | Euclidean exterior identity for every `n`, `k` | C-witness | 22 |
| `nonempty_boundedBallExterior_ofOpens_ballOpens` | nonempty Euclidean exterior for every `k` | C-dim0; D-witness | 16 |
| `boundedBallExteriorChartedSpace` | nonzero-dimensional bounded exterior atlas | D-chart | 7 |
| private `boundedBallExteriorChartedSpace_succ` | general atlas agrees with the successor atlas | D-chart | 5 |
| `isManifold_boundedBallExteriorChartedSpace` | bounded exterior is a `C^k` manifold | D-chart; D-k∞ | 12 |
| `boundary_boundedBallExteriorChartedSpace` | boundary is the embedded unit sphere | D-chart | 11 |
| `interior_boundedBallExteriorChartedSpace` | interior avoids the embedded closed ball | D-chart | 12 |
| `contMDiff_subtypeVal_boundedBallExteriorChartedSpace` | bounded exterior inclusion is `C^k` | D-chart; D-k∞ | 12 |

## Verification on the exact head

* `lake build --iofail` on the six edited modules and all 91 unique direct importers: **PASS**,
  24,724 jobs, no full-library build.
* External consumer importing only `BoundedBallExterior`: **PASS**. It instantiates the Euclidean
  identity at `n = 0`, `k = 0`, the nonempty witness at `m = 0`, `k = 0`, the new radial API, and
  the general open-embedding theorem.
* External numerical Q3 consumer: **PASS** for `unitBallParameter 1 = 0`, the radial value at
  zero, the empty target sphere at `R = 1`, the `R = 1/2` set distinction, and the
  zero-dimensional nonemptiness failure.
* Scoped lint against `b6b2d08d64b6f2d9b41875c56f4695859492ee98`: **PASS** (`local-sources:
  PASS`), receipt `560981e9a53a-20261229T040436-325otvjl`.
* Scoped axioms against the same base: **PASS**, six changed modules, 294 declarations, zero
  violations.
* Scoped module-system check on precisely those 97 built modules: **PASS**, 97/97.
* No full build, push, or publication was performed. The whole-library module-system inventory was
  not used as a gate; the separately scoped check above is the applicable result.
