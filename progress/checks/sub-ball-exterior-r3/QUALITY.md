# Quality pass — `pr/sub-ball-exterior-r3` (thirteenth-note TauCeti#70405 repair)

- **Roadmap:** `Roadmap: GeometricTopology`; GT1.2.01–1.2.04.
- **Original PR head:** `06095834422c706533715fe2dfa49f190d2639e1`.
- **Upstream merge:** `dd26dc68365111eccbb57cb23c9f3a6e95bd9d29`, joining that head to `889d196cf3a0de6adc10f4af973ade7627be7052`.
- **Exact repair head:** `b215155384b0bac8d1bb5a0cd0a0779138739fe6`.
- **Scope:** +230/−286 across five existing `TauCeti/` files; no new file and no `BoundarySum.lean` change.
- **Exact-head checks:** 12,078-job warning-fatal build, five source replays, 27 standard-only reports, native LocalAxioms 241/0, focused module-system check, and exact-base scoped lint (234 declarations/zero new findings).

All 51 added or changed declarations are covered below, including private helpers. Q2 searches were performed by name and statement against current upstream main, pinned Mathlib, the accepted r2 sources, and the public #70405 head. Q4 checks arbitrary dimensions/universes and the ordinary-import one-dimensional consumer; private/deleted names have a negative consumer. Q5 uses the character-counted span script; the inherited `ballExteriorBoundaryDiffeomorph` span 51 is unchanged from the base, while every new or changed declaration has span at most 28.

## Declaration-specific Q1–Q5

### 1. `openBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 3 lines (limit 50); all source lines are at most 100 characters.

### 2. `mem_openBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 7 lines (limit 50); all source lines are at most 100 characters.

### 3. `openBall_zero_one`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 7 lines (limit 50); all source lines are at most 100 characters.

### 4. `mem_unitBallOpens`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 4 lines (limit 50); all source lines are at most 100 characters.

### 5. `mem_unitBallOpens_iff_mem_ball`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 4 lines (limit 50); all source lines are at most 100 characters.

### 6. `mem_closure_unitBallOpens`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 4 lines (limit 50); all source lines are at most 100 characters.

### 7. `univBallToOpenBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is retained for the bounded radial source and its unit-sphere parametrization; the other structures are needed to state the construction, and no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 6 lines (limit 50); all source lines are at most 100 characters.

### 8. `surjective_univBallToOpenBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is retained for the bounded radial source and its unit-sphere parametrization; the other structures are needed to state the construction, and no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 11 lines (limit 50); all source lines are at most 100 characters.

### 9. `unitBallParameter`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 2 lines (limit 50); all source lines are at most 100 characters.

### 10. `sq_sub_one_pos`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1`, `R ^ 2 - 1 = 0`, so the claimed positivity fails.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 6 lines (limit 50); all source lines are at most 100 characters.

### 11. `unitBallParameter_pos`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1`, `unitBallParameter R = 0`, so positivity fails.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 4 lines (limit 50); all source lines are at most 100 characters.

### 12. `unitBallParameter_mul_sqrt_aux`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1`, the left side is `0 * 0 = 0`, not `1`.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 6 lines (limit 50); all source lines are at most 100 characters.

### 13. `unitBallParameter_sq_mul_aux`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1`, the left side is `0 ^ 2 * 0 = 0`, not `1`.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 12 lines (limit 50); all source lines are at most 100 characters.

### 14. `norm_univBallToOpenBall_common`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1`, the conjunct `0 < R ^ 2 - 1` is false; the other data can be arbitrary.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 12 lines (limit 50); all source lines are at most 100 characters.

### 15. `norm_univBallToOpenBall_exp_unitBallParameter_smul`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is retained for the bounded radial source and its unit-sphere parametrization; the other structures are needed to state the construction, and no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 12 lines (limit 50); all source lines are at most 100 characters.

### 16. `norm_univBallToOpenBall_lt_one_iff`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` and `x = 0`, the left side is true while `0 < 0` is false.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 18 lines (limit 50); all source lines are at most 100 characters.

### 17. `time_nonneg_iff_one_le_norm_univBallToOpenBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` and `t = 0`, the left side is true while `1 ≤ 0` is false.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 21 lines (limit 50); all source lines are at most 100 characters.

### 18. `norm_univBallToOpenBall_eq_one_iff`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` and `x = 0`, the left side is false while `0 = 0` is true.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 17 lines (limit 50); all source lines are at most 100 characters.

### 19. `univBallToOpenBall_image_sphere`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` in a nontrivial space, the source sphere has radius zero but the target unit sphere is nonempty.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 27 lines (limit 50); all source lines are at most 100 characters.

### 20. `preimage_sphereBicollar_ballExterior`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the inherited injectivity and positive-radius hypotheses are used to identify the nonnegative radial preimage; no new minimality example was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 17 lines (limit 50); all source lines are at most 100 characters.

### 21. `connectedSpace_ballExterior`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the inherited Hausdorff, preconnectedness, properness and rank hypotheses are retained; no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 16 lines (limit 50); all source lines are at most 100 characters.

### 22. `imageOpenUnitBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 5 lines (limit 50); all source lines are at most 100 characters.

### 23. `imageUnitSphere`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 5 lines (limit 50); all source lines are at most 100 characters.

### 24. `imageClosedUnitBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 5 lines (limit 50); all source lines are at most 100 characters.

### 25. `boundedBallExterior`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 5 lines (limit 50); all source lines are at most 100 characters.

### 26. `mem_imageOpenUnitBall_iff`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 7 lines (limit 50); all source lines are at most 100 characters.

### 27. `boundedBallExterior_sdiff_imageUnitSphere`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the remaining typeclasses are needed to state the embedding or open set; there is no numerical or manifold hypothesis to weaken, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 8 lines (limit 50); all source lines are at most 100 characters.

### 28. `isOpenEmbedding_bounded`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 ≤ k` is needed for the equal-dimension local-diffeomorphism argument; `T2Space` and `BoundarylessManifold` are not assumed, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 16 lines (limit 50); all source lines are at most 100 characters.

### 29. `boundedRadialBicollar`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is retained for the bounded radial source and its unit-sphere parametrization; the other structures are needed to state the construction, and no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 7 lines (limit 50); all source lines are at most 100 characters.

### 30. `range_boundedRadialZeroSlice`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` in a nontrivial space, the parameter is zero so the zero-slice range collapses, unlike the nonempty unit sphere.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 12 lines (limit 50); all source lines are at most 100 characters.

### 31. `isBicollar_boundedRadialBicollar`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the stated differentiability bounds are used by the local-diffeomorphism or manifold construction; no minimality counterexample was constructed for the retained manifold instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 10 lines (limit 50); all source lines are at most 100 characters.

### 32. `boundedRadialBicollar_apply`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is retained for the bounded radial source and its unit-sphere parametrization; the other structures are needed to state the construction, and no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 13 lines (limit 50); all source lines are at most 100 characters.

### 33. `preimage_boundedRadialBicollar`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 1` and `t = 0`, `0 ≤ t` is true but `1 ≤ 0` is false, so the preimage characterization fails.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 17 lines (limit 50); all source lines are at most 100 characters.

### 34. `imageClosedUnitBall_eq_range`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: checked — at `R = 0.5`, the closed unit ball is not contained in the source ball, so the range identification cannot be used.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 8 lines (limit 50); all source lines are at most 100 characters.

### 35. `isCompact_imageClosedUnitBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is needed for the range identification of the embedded closed unit ball; no Hausdorff assumption is made and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 8 lines (limit 50); all source lines are at most 100 characters.

### 36. `isOpen_boundedBallExterior_sdiff`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `T2Space M` is used to make the compact embedded closed ball closed; no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 9 lines (limit 50); all source lines are at most 100 characters.

### 37. `isLocalDiffeomorph_boundedRadialBicollar`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the stated differentiability bounds are used by the local-diffeomorphism or manifold construction; no minimality counterexample was constructed for the retained manifold instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 22 lines (limit 50); all source lines are at most 100 characters.

### 38. `contMDiff_boundedRadialBicollar`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — the stated differentiability bounds are used by the local-diffeomorphism or manifold construction; no minimality counterexample was constructed for the retained manifold instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 18 lines (limit 50); all source lines are at most 100 characters.

### 39. `boundedBallExteriorSuccChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 8 lines (limit 50); all source lines are at most 100 characters.

### 40. `boundary_boundedBallExteriorSuccChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 11 lines (limit 50); all source lines are at most 100 characters.

### 41. `interior_boundedBallExteriorSuccChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 15 lines (limit 50); all source lines are at most 100 characters.

### 42. `isManifold_boundedBallExteriorSuccChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 15 lines (limit 50); all source lines are at most 100 characters.

### 43. `contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 20 lines (limit 50); all source lines are at most 100 characters.

### 44. `nonempty_boundedBallExterior_ofOpens_openBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `1 < R` is used for the Euclidean exterior identity and the unit-vector witness in the source; no independent minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 28 lines (limit 50); all source lines are at most 100 characters.

### 45. `boundedBallExteriorChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 16 lines (limit 50); all source lines are at most 100 characters.

### 46. `boundedBallExteriorChartedSpace_succ`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 15 lines (limit 50); all source lines are at most 100 characters.

### 47. `isManifold_boundedBallExteriorChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 14 lines (limit 50); all source lines are at most 100 characters.

### 48. `boundary_boundedBallExteriorChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 13 lines (limit 50); all source lines are at most 100 characters.

### 49. `interior_boundedBallExteriorChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 15 lines (limit 50); all source lines are at most 100 characters.

### 50. `contMDiff_subtypeVal_boundedBallExteriorChartedSpace`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `NeZero n`, `1 < R`, the differentiability bound, and the charted/manifold instances are used to form the side atlas; no independent minimality counterexample was constructed for the structural instances.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 16 lines (limit 50); all source lines are at most 100 characters.

### 51. `isLocalDiffeomorph_univBallToOpenBall`

- Q1: checked — the statement, visibility, and canonical placement implement the requested repair without a duplicate public API.
- Q2: checked — searched upstream main, pinned Mathlib, the accepted r2 source, and the public #70405 head by name and defining construction; no competing declaration was found.
- Q3: declined — `InnerProductSpace` is retained for the smooth local-diffeomorphism proof; the other radial homeomorphism data are needed to state it, and no minimality counterexample was constructed.
- Q4: checked — universe and instance arguments are used as stated; the ordinary-import consumer checks the public interface and the negative consumer checks privacy where applicable.
- Q5: checked — declaration span 22 lines (limit 50); all source lines are at most 100 characters.
