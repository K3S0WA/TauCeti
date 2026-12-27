# Quality pass — TauCeti#70404 second review repair

- **Branch:** `pr/sub-morse-triad-r2`.
- **Exact head:** `0b0c7c29f51bc69991acbaace1d95499f88a4ea3`.
- **Exact upstream base:** `c564c6809e20ce0e993ffd41f1f2b6197a11b1ac`.
- **Diff:** six `TauCeti/` files, +620/-1; no other path changed. The new `Existence.lean` has 460 lines.

Quality pass:
- Q1 Mathlib duplicates: checked — exact-name searches in the pinned Mathlib found no `boundaryHeight`,
  `triadInterpolation`, `criticalPoints_const_sub`, interior-Morse equivalence, replacement criterion,
  or excellent-triad existence declaration. The repair uses `AffineMap.lineMap`,
  `ContMDiffMap.eventually_mapsTo`, `Function.extend_comp`, the existing scalar-composition theorem,
  and the interior chart identities rather than duplicating them. See `duplicate-mathlib-search.log`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the exact-base search found none of the
  removed names or the new replacement name. Live GitHub issue searches at 2026-12-27T08:29Z found
  only TauCeti#70404 for `isTriadFunction_of_eqOn_nhdsSet_boundary_of_mem_Ioo` and
  `isMorse_comp_subtypeVal_interior_iff`, and zero open PRs for `criticalPoints_const_sub`. See
  `open-pr-search.md`.
- Q3 Hypotheses: declined for the topological hypotheses on `W` (Hausdorff, sigma-compact or
  compact): no new counterexamples were constructed for those inherited existence-theorem
  hypotheses. All changed hypotheses were otherwise checked. Nonnegativity and the unit-interval
  bounds are necessary: a negative boundary height has an affine combination with `χ ∈ (0,1)`
  giving a spurious zero, and `ρ x = 0` with `χ x < 0` or `χ x > 1` gives spurious endpoints.
  The boundary inclusion is necessary: an end containing an interior zero contradicts the asserted
  strict interior bounds and replacement fibres. Boundary agreement must be on a neighbourhood, not
  just at boundary points: on `[0,1]`, `x²` agrees with `x` at both ends but is critical at zero.
  `MapsTo` and smoothness are needed for the interior values and the structure fields. Endpoint
  values suffice for the fibre equivalences; neighbourhood agreement is used only for noncriticality
  at the boundary. No separate differentiability or manifold premise was added to the interior Morse
  equivalence: either side already entails smoothness, and the reverse implication is proved from
  the interior chart identities. Closed disjoint ends and the boundary equality are necessary for
  the explicit seed and excellent-function theorems.
- Q4 Section variables: checked — unnecessary compactness and differentiability premises are removed,
  and the remaining private approximation theorem explicitly omits its unused compactness instance.
  Exact-base scoped lint reports 225 declarations with no unused-section-variable finding.
- Q5 Proofs of at most 50 lines: checked — the conservative declaration-span audit reports maxima
  24, 30, 50, 42, 50 and 29 lines for the six files in the order below. The actual `long_lines.py`
  check also passes.

Files (upstream numstat):
- `TauCeti/Algebra/Order/Ring/Basic.lean`: +33/-0.
- `TauCeti/Geometry/Manifold/Boundary/Interior.lean`: +16/-0.
- `TauCeti/Geometry/Manifold/Morse/Interior.lean`: +44/-0.
- `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean`: +55/-1.
- `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean`: +460/-0.
- `TauCeti/Topology/Algebra/Support.lean`: +12/-0.

Exact-head checks on `0b0c7c29f51bc69991acbaace1d95499f88a4ea3`:
- Six-module ordinary `lake build`: **12,898 jobs, pass**.
- All six exact-source warning-fatal replays: **pass**.
- Ordinary-import consumer: **pass**, with 15 axiom reports containing only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Native LocalAxioms: **230 declarations, zero violations**.
- Exact-base scoped lint: **225 declarations, 13 environment linters, no findings**.
- Forbidden-construct scan, source hashes, clean status, immutable predecessor refs, line lengths
  and declaration spans: **pass**.

Two implementation notes:
- `boundaryHeight` and `triadInterpolation` retain `@[expose]`: at Lean 4.38.0-rc2 the exported
  `boundaryHeight_apply` proof by `rfl` is rejected without it. The same module-system requirement
  applies to the line-map definition. This is a compatibility correction to the review suggestion,
  not a hidden axiom or a new assumption.
- A global `lake build --wfail` is not claimed to pass. It replays pre-existing Mathlib bibliography
  warnings from dependency traces and exits 1 even after an ordinary build succeeds and all six
  target sources pass `-DwarningAsError=true`. The ordinary build and the six direct warning-fatal
  replays are recorded separately, so this upstream warning behavior is not mistaken for a Morse
  defect or silently treated as a successful global run.

No full verifier or external CI was run or claimed. No push, PR, issue or comment was made. No
`sorry`, new axiom, `native_decide`, `set_option`, anonymous example, library Consumer/Checks/Examples
file, collar result, gluing result or handle result was added.
