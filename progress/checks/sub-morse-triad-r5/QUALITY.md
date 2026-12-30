# Quality pass for TauCeti#70404 note-26A

Candidate: `e72fecff80c84c899f8d31ca58e86341e5c999a6`.
Exact base: `e2c8ac2987a2e87e2003d6742532d36824f7ad20`.
Scope: 39 changed source declarations and the one generated additive declaration below.

Quality pass:
- Q1 Mathlib duplicates: checked — `reuse-initial.log` contains the broad initial searches and
  `reuse-final.log` contains a name-and-statement search for every declaration below over all
  current `Mathlib/**/*.lean` and `TauCeti/**/*.lean`, including private and additive/
  multiplicative forms. No existing replacement was found. The proof uses `AffineMap.lineMap`,
  `Convex.lineMap_mem`, `add_eq_zero_iff_of_nonneg_left`, `mul_pos`, `contMDiff_of_mulTSupport`,
  `Function.extend_comp`, `Manifold.metrizableSpace`, and the sigma-compact strong Morse
  approximation rather than reproving them.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — every one of the 40 entries also has
  an exact-base query in `reuse-final.log` and an open-PR API query in `open-pr-search.log`. All
  40 open-PR searches completed; every hit was #70404 itself, and no other open PR was returned.
  The splice declarations are a relocation of the existing API, not a second copy. The older
  `ContMDiff.extend_one_of_mulTSupport_subset` applies to an open subtype with the *same* model as
  its ambient manifold, so it cannot replace the interior theorem whose source model is `𝓘(𝕜,E)`.
- Q3 Hypotheses: declined — the unproved minimality alternatives are listed explicitly as D1–D4;
  all other dispositions, including the required numerical counterexamples, are below.
- Q4 Section variables: checked — all 40 entries were checked against their local sections;
  `signatures.log` records `@check` for every changed public declaration, private declarations and
  every `omit` were inspected in source, and warning-fatal builds plus scoped lint reported no
  unused-argument finding. No declaration retains a section variable or instance it does not use.
- Q5 Proofs of at most 50 lines: checked — `q5-spans-final.log` recomputes all 40 spans at this
  head: 39 source declarations and the generated additive theorem, maximum 47. The longer Cerf
  proofs flagged by the naive whole-file scan are unchanged from the base and not declarations
  added or changed by this PR. `long-lines-final.log` is empty; all lines are at most 100
  characters. The actual checker covered all 8 changed sources and all 11 external Lean files;
  `line-check-files-final.txt` records the complete set.

## Q3 declined alternatives (explicitly not claimed to be counterexample-checked)

* **D1, model classes.** For the geometric declarations, the various `NontriviallyNormedField`,
  `NormedAddCommGroup`, `NormedSpace`, `FiniteDimensional`, `TopologicalSpace`, `ChartedSpace`, and
  `IsManifold` alternatives were not independently refuted. Hausdorff alternatives were not
  independently refuted either. They remain at the standard manifold API level; no stronger
  minimality claim is made.
* **D2, regularity premises.** The moved `hβ`, `h₀`, `h₁`, joint-family `ContMDiff`, and related
  regularity premises were not each given a new nonsmooth counterexample. Their statements were
  not generalized by this repair.
* **D3, boundary/existence premises.** The hypotheses `V₀ ∪ V₁ = I.boundary M` or
  `V₀ ∪ V₁ ⊆ I.boundary M`, and all premises of the two private approximation lemmas, were not
  independently minimized. In particular `hU`, `hbU`, `hC`, `hgs`, `hgm`, and `hgval` were not
  each refuted.
* **D4, compactness alternatives.** **Sigma-compactness is declined:** no non-sigma-compact
  manifold satisfying all other hypotheses while lacking the perturbation was checked. The
  instance is retained because the proof uses it for metrizability/normality and for the strong
  approximation on the interior, not because necessity is claimed. Compactness in the final
  excellent-function theorem is likewise declined, with no noncompact counterexample claimed.

## Checked counterexamples and statement-level necessities

* `mul_add_mul_eq_zero_iff_of_pos`: `[Semiring R]`, `[PartialOrder R]`, and
  `[IsStrictOrderedRing R]` are needed to state the class-based signature. The other hypotheses
  were refuted one at a time in `Counterexamples.lean`, compiled with warnings as errors:
  - `0 < a + b` fails at `a=b=0`, `r=s=1`: the left side is true and the right side is false;
  - `0 < s` fails at `a=1`, `b=r=s=0`, with positive weight sum;
  - `0 ≤ r` fails at `a=b=s=1`, `r=-1`;
  - `0 ≤ a` fails at `a=-1`, `b=2`, `r=1/2`, `s=1`;
  - `0 ≤ b` fails at `a=2`, `b=-1`, `r=1`, `s=1/2`;
  - replacing strict ordered semirings by a merely ordered product semiring fails in `ℝ × ℝ` at
    `a=(1,0)`, `b=(0,1)`, `r=0`, `s=(0,1)`. All other inequalities hold, the product is zero,
    and the right side is false.
* `[One N]` in `extend_one_of_mulTSupport_subset_interior` is needed to state both the literal
  `1` and `mulTSupport`; this was checked against their definitions, not justified by the proof.
  The theorem is non-vacuous over `ℝ` (`one_ne_zero`). The generated additive form uses `[Zero N]`.
* The extension support premise fails for `M=[0,1]`: in the multiplicative case `g=0` on the
  interior extends by `1` at a boundary point, and in the additive case `g=1` extends by `0`.
  Both extensions are discontinuous and their supports leave the interior. A step discontinuity
  at an interior point refutes dropping `hg` while keeping the support premise.
* The splice zero/one cutoff premises fail on constant data: cutoff `0`, `g₀=2`, `g₁=3` gives
  value `2`, not `3`; cutoff `1` gives `3`, not `2`. These are also in `Counterexamples.lean`.
* `mem_Ioo_of_mem_interior`: on `[0,1]`, take `V₀={1/2}`, `V₁=∅`, and `f=(x-1/2)^2`.
  The triad certificate holds, `hV` fails, and the interior value at `1/2` is `0`, not in
  `(0,1)`. In `mem_Ioo_iff`, dropping the triad certificate permits the same endpoint-free
  counterexample with `f=2` at a point outside the chosen ends.
* `of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo`, on `[0,1]` with ends `{0}` and
  `{1}`: `f=f₀=2x-x²` refutes dropping `hf₀` (critical at `1`); `f₀=x`, `f=1/2` refutes
  dropping `heq`; `f₀=x` with `f=x` except at `1/2` refutes dropping `hfs`; and `f₀=x` with
  `f=x` minus an interior bump of height `1/2` at `1/2` refutes dropping `hgval`.
  For the boundary-containment premise, take `V₀={1/2}`, `V₁={0,1}`,
  `f₀=4(x-1/2)^2`, and `f=f₀` plus a sufficiently small positive interior bump at `1/2`.
* Closedness of `V₀` and `V₁` follows necessarily from their being the exact zero and one fibres;
  disjointness follows from `0≠1`. The shared-point choice `V₀=V₁={0,1}` on `[0,1]` is the
  counterexample to disjointness.
* The private interpolation facts have the direct scalar obstructions: nonnegativity of
  `boundaryHeight` fails at `ρ=-1`; at `ρ=log 3`, `χ=2` makes the splice zero and `χ=-1`
  makes it one, while the corresponding right-hand conjunctions are false. At `ρ=0`, `χ=2`
  takes the splice outside `[0,1]`. Dropping the derivative-nonzero premise fails for `ρ=0`.
  A nonzero derivative of `ρ=|x|` at zero cannot be assumed, and the transformed height retains
  the cusp. `boundaryHeight_lt_one` and `boundaryHeight_eq_zero_iff` intentionally need no sign
  hypothesis.
* `mem_first_end_of_chi_eq_and_rho_eq_zero`: `a=b` permits a shared endpoint with `ρ=0` and
  falsifies the claimed membership in `V₀`; removing the specified value on `V₁` permits the
  same counterexample. Full minimality of the other helper premises is declined in the table.

## Declaration-specific Q3/Q4/Q5

Each row's Q3 status starts with `checked` only where no alternative is left under D1–D4.
Q4 is `checked` for every row, as described above. Q5 spans are the final measured declaration
spans, including documentation in the conservative count.

| Declaration | Q3 disposition | Q5 span |
|---|---|---:|
| `mul_add_mul_eq_zero_iff_of_pos` | checked: class parameters needed to state; all five scalar hypotheses have the compiled counterexamples above | 23 |
| `contMDiffAt_comp_subtypeVal_interior_iff` | declined (D1); checked that no regularity of `f` is assumed and all section binders occur in the statement | 17 |
| `contMDiff_comp_subtypeVal_interior_iff` | declined (D1); checked that no regularity of `f` is assumed and all section binders occur in the statement | 14 |
| `extend_one_of_mulTSupport_subset_interior` | declined (D1); `[One N]` needed to state, `hg` and `hs` have the extension counterexamples | 26 |
| generated `extend_zero_of_tsupport_subset_interior` | declined (D1); `[Zero N]` needed to state, `hg` and `hs` have the additive extension counterexamples | 26 |
| `cutoffSplice` | checked: function data only, no hypotheses | 3 |
| `cutoffSplice_apply` | checked: function data only, no hypotheses | 4 |
| `cutoffSplice_apply_eq` | checked: function data only, no hypotheses | 6 |
| `cutoffSplice_self` | checked: function data only, no hypotheses | 5 |
| `cutoffSplice_of_eq_one` | checked: cutoff-one premise has the compiled `2`/`3` counterexample | 5 |
| `cutoffSplice_of_eq_zero` | checked: cutoff-zero premise has the compiled `2`/`3` counterexample | 6 |
| `cutoffSplice_eventuallyEq_right` | checked: the local-one premise has the same constant-function counterexample; topology is needed to state germs | 5 |
| `cutoffSplice_eventuallyEq_left` | checked: the support premise fails with cutoff one and unequal endpoints; topology is needed to state support and germs | 10 |
| `ContMDiff.cutoffSplice` | declined (D1, D2) | 5 |
| `contMDiff_uncurry_cutoffSplice` | declined (D1, D2); public signature checked after the relocation | 18 |
| `criticalPoints_const_sub` | declined (D1); checked that `c` and `f` need no regularity hypotheses | 17 |
| `isMorse_comp_subtypeVal_interior_iff` | declined (D1); checked that no regularity of `f` is assumed, and bare `simp` succeeds | 28 |
| `IsTriadFunction.mem_Ioo_iff` | declined (D1); the need for the triad certificate is checked above | 13 |
| `IsTriadFunction.mem_Ioo_of_mem_interior` | declined (D1); `hV` has the checked `[0,1]` counterexample | 6 |
| `IsTriadFunction.mapsTo_criticalPoints_Ioo` | declined (D1); `hV` has the same checked `[0,1]` counterexample; the changed proof reuses `mem_Ioo_of_mem_interior` and `criticalPoints_subset_interior` | 7 |
| `IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo` | declined (D1, D3); `hf₀`, `hfs`, `heq`, and `hgval` have the checked counterexamples | 31 |
| `boundaryHeight` | checked: real function data only | 4 |
| `boundaryHeight_apply` | checked: real function data only | 5 |
| `ContMDiff.boundaryHeight` | declined (D1); regularity is necessary for the transformed height, as the cusp example shows | 9 |
| `boundaryHeight_nonneg` | checked: `ρ=-1` gives a negative height | 7 |
| `boundaryHeight_lt_one` | checked: no sign or topology hypothesis is used | 6 |
| `boundaryHeight_eq_zero_iff` | checked: no sign hypothesis is needed; the exponential is never zero and equals one only at zero | 12 |
| `cutoffSplice_mem_Icc` | checked: `ρ=-1` and `χ=2` refute the two range hypotheses | 11 |
| `cutoffSplice_eq_zero_iff` | checked: negative height and out-of-range cutoff give false positives, including `ρ=log 3`, `χ=2` | 11 |
| `cutoffSplice_eq_one_iff` | checked: the analogous counterexamples include `ρ=log 3`, `χ=-1` | 17 |
| `notMem_criticalPoints_boundaryHeight` | declined (D1); `ρ=0` makes both derivatives zero | 18 |
| `mem_first_end_of_chi_eq_and_rho_eq_zero` | declined for full minimality of `hV`, `hρ`, `hχx`, `hρx`; `hab` and `hχ₁` have the shared-endpoint counterexample | 14 |
| `cutoffSplice_eq_zero_iff_mem` | declined (D3); the cutoff and range premises are covered by the fibre counterexamples above | 14 |
| `cutoffSplice_eq_one_iff_mem` | declined (D3); the cutoff and range premises are covered by the fibre counterexamples above | 16 |
| `isTriadFunction_cutoffSplice` | declined for full minimality of `hV`, `hρ`, `hχ`, `hχ₀`, `hχ₁`, `hχr`; the component counterexamples above were checked | 46 |
| `exists_relative_approximation` | declined (D1, D3, D4), especially sigma-compactness | 45 |
| `exists_extended_of_approximation` | declined (D1, D3); no extra sigma-compact instance remains | 47 |
| `IsTriadFunction.exists_isTriadFunction_isMorseOn_interior` | declined (D1, D3, D4), especially sigma-compactness | 19 |
| `IsClosed.exists_isTriadFunction` | declined (D1, D3, D4); closedness and disjointness are checked by fibres and `0≠1` | 22 |
| `IsClosed.exists_isTriadFunction_isExcellent` | declined (D1, D3, D4); closedness and disjointness are checked by fibres and `0≠1` | 13 |
