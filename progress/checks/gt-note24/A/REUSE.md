# Declaration-specific reuse record

## Sources read and APIs reused

Before editing, the complete local sources for `Diffeomorphism/Topology.lean`,
`Diffeomorphism/Open.lean`, `SmoothApprox/Basic.lean`, `SmoothApprox/Parametric.lean`,
`SmoothApprox/NearbyFamilies.lean`, and Mathlib `Topology/Homotopy/Basic.lean` were read.
Focused follow-up sources included `ContMDiffMap/Chart/{SmoothEvaluation,Banach,FiniteAtlas,
Curry,Opens,Smoothing}.lean` and `SmoothEmbedding/Euclidean.lean`.

The proof reuses:

- `Continuous.exists_contMDiff_approx_and_eqOn` and `ContMDiffMap.dense_setOf_contMDiff`;
- `ContMDiffMap.contMDiff_eval_finiteAtlas`, the finite-atlas norm and seminorm topology;
- `ContMDiffMap.continuous_manifoldWeakWhitneyCurry` and `manifoldWeakWhitneyCurry_apply`;
- `ContinuousMap.Homotopy.affine`, `ContMDiffMap.codRestrictOpens` and `compOpens`;
- `Diffeomorph.isOpen_range_toContMDiffMap` and `ContMDiffMap.continuousOn_toDiffeomorph`;
- `IsLocalDiffeomorph.diffeomorphOfBijective` and the inverse-function characterization;
- `TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact` and
  `exists_contMDiffOn_retraction`.

## Local name and statement searches

`logs/reuse-searches.log` records exact-name and statement-oriented searches over current
TauCeti and pinned Mathlib. Before the new file, no `exists_homotopy_ofSmoothFamily`,
`exists_retractAffineHomotopy`, or `affine_embeddedFamily_eq` declaration existed. The only
homotopy/`ofSmoothFamily` matches after the change are this new module and its documentation.
Existing APIs are used rather than restated under new names.

## Open PR searches (read-only)

GitHub Search API returned `total_count = 0`, `incomplete_results = false` for both:

- `repo:TauCetiProject/TauCeti is:pr is:open ofSmoothFamily`
- `repo:TauCetiProject/TauCeti is:pr is:open exists_homotopy_ofSmoothFamily`

These supplement the launch record in `../launch-search.json`, which already found no exact open
PR for `ofSmoothFamily`. No PR, issue, comment, push, or external CI action was performed.
