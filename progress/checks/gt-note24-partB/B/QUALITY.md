# Direction B quality pass

## Q1–Q2: reuse and duplicates

Searches in `reuse-searches.log` cover declaration names and defining statements in current
Tau Ceti, exact-base Tau Ceti (`addc90d241877d5c6b91cbe09b4d502bc85bd91c`), and pinned Mathlib.
`open-pr-search.json` records fresh zero-hit open-PR queries for eight distinctive public names;
the launch's zero-hit `ofSmoothFamily` and `GT3.2.06` searches are retained as well.
No existing smooth-adjoint equivalence, absolute-value counterexample, oscillating family, or
strict induced-topology comparison was found. The search did expose
`ContMDiffMap.continuous_manifoldWeakWhitneyCurry`; the initial local curry argument was removed
and that theorem is now reused rather than duplicated. No public declaration is a renamed
Mathlib theorem.

## Q3: hypotheses

All field, normed-space, charted-space, and `IsManifold` instances are needed to state the
corresponding manifold/map operations. `CompactSpace M` is needed for the existing weak-Whitney
topology on diffeomorphisms. `LocallyCompactSpace E` is retained for evaluation/continuous
uncurrying, and `LocallyCompactSpace E'` for the curry/evaluation comparison. No `CompactSpace P`,
nonemptiness, boundarylessness, Hausdorff, or second-countability assumption is added. The local
compactness assumptions are part of the precise API being compared, not hidden smoothness
assumptions; no stronger generalization without them is claimed. The oscillation denominator is
`k+1`, so no separate nonzero-index hypothesis is needed. Every other declaration is closed over
these general variables or is a concrete circle statement with no additional hypotheses.

## Q4: section variables

The changed-source warning-fatal replay, warning-fatal module build, and exact-base scoped lint
report no unused section variables or automatically included unused arguments. Product
projections remain ordinary; all subtype projections use `.val`/`.property` as required by the
style linter.

## Q5: proof and declaration spans

`declaration-spans.log` lists all 50 public and private declarations. Maximum span is **48**;
there are no declarations over 50 lines and no source lines over 100 characters.

| Declaration | Purpose/reuse | Span |
|---|---|---:|
| `SmoothFamily` | Raw diffeomorphism families with jointly smooth adjoints | 5 |
| `ContinuousSmoothFamily` | Continuous maps with jointly smooth adjoints | 6 |
| `SmoothFamily.adjoint` | Bundles a smooth family's adjoint | 5 |
| `SmoothFamily.ofSmoothFamily` | Uses the existing constructor | 7 |
| `SmoothFamily.ofSmoothFamily_apply` | Existing computation rule | 10 |
| `ContinuousSmoothFamily.adjoint` | Adjoint of the restricted codomain | 8 |
| `ofSmoothFamilyMap` | Restricts the smooth-families map's codomain | 6 |
| `ofContinuousSmoothFamily` | Unbundles the inverse | 7 |
| `ofSmoothFamilyEquiv` | Proves both inverse laws | 13 |
| `continuous_adjoint` | Uses continuous uncurrying | 13 |
| `jointWeakWhitneyTopology` | Induced joint adjoint topology | 8 |
| `compactOpenTopology` | Induced compact-open topology | 11 |
| `continuous_ofSmoothFamily` | Reuses existing curry/evaluation APIs | 25 |
| `jointWeakWhitney_le_compactOpen` | Positive coarseness comparison | 15 |
| `continuousCircleRotationHom` | Smooth circle rotations as a continuous map | 6 |
| `continuousCircleRotationHom_apply` | Rotation computation rule | 5 |
| `absRotationFamily` | The prescribed `\|t\|` family | 5 |
| `absRotationFamily_apply` | Counterexample computation rule | 7 |
| `absRotationFamily_notMem_range_ofSmoothFamily` | One-sided derivative contradiction | 48 |
| `oscillatingPhase` | Global power/imaginary-part representation | 5 |
| `oscillatingPhase_exp` | Exact sine formula | 10 |
| `oscillatingRotationFamily` | Jointly smooth oscillating family | 13 |
| `oscillatingRotationFamily_apply` | Oscillation computation rule | 5 |
| `circleIdentitySmoothFamily` | Constant identity family | 6 |
| `tendsto_ofSmoothFamily_oscillating` | Compact-open convergence to identity | 20 |
| `hasDerivAt_oscillatingRotationFamily_zero` | Derivative `i z` | 14 |
| `CircleSmoothFamily` | Concrete carrier abbreviation | 4 |
| `not_continuous_adjoint_compactOpen_circle` | Inverse comparison is not continuous | 21 |
| `jointWeakWhitney_lt_compactOpen_circle` | Strict induced-topology comparison | 14 |

### Private declarations (Q1–Q5 included)

| Declaration | Purpose/reuse | Span |
|---|---|---:|
| `forgetCompactOpen` | Composition of existing forgetful maps, used only for adjoints | 5 |
| `absPhase` | Continuous `t ↦ exp(i\|t\|)` phase | 4 |
| `contMDiff_oscillatingPhase` | Smoothness via powers and complex inclusion | 9 |
| `abs_oscillatingPhase_le` | Uniform `1/(k+1)` phase bound | 6 |
| `oscillatingPhaseMap` | Bundled continuous phase | 4 |
| `ofSmoothFamily_oscillating` | Identifies postcomposition by rotations | 9 |
| `ofSmoothFamily_circleIdentity` | Identity family's continuous map | 10 |
| `dist_exp_zero_exp_phase_le` | Existing complex exponential norm estimate | 7 |
| `tendsto_oscillatingPhaseMap` | Uniform phase convergence | 16 |
| `hasDerivAt_oscillatingPhase_exp_zero` | Scalar phase derivative one | 13 |
| `oscillatingPhase_one` | Phase vanishes at angle zero | 5 |
| `circleTestCurve` | Smooth curve `t ↦ (exp(it),1)` | 6 |
| `circleCoe` | Smooth complex inclusion | 4 |
| `scalarTest` | Pre/postcomposition of adjoints | 6 |
| `adjointTest` | `scalarTest` on a smooth family | 6 |
| `continuous_scalarTest` | Reuses composition continuity | 16 |
| `continuous_adjointTest` | Induced-domain wrapper for `scalarTest` | 8 |
| `continuous_fderiv_zero_one` | Chart derivative evaluation at zero | 24 |
| `adjointTest_oscillating_deriv` | Scalar test derivative `i` | 10 |
| `adjointTest_identity_deriv` | Identity test derivative zero | 9 |
| `tendsto_oscillating_compactOpen` | Induced-topology convergence | 8 |
