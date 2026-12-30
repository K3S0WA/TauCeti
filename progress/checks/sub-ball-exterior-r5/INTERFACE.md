# TauCeti#70405 round-5 interface and reuse plan

Status: written before any Lean edit, after reading the complete merged sources, AGENTS.md,
PR description, findings, review rules, all official rubrics and the naming guide.
Checkout: `pr/sub-ball-exterior-r5` at `b931051502c0622d9d229f77b08b4f1c898ba408`.
Initial searches: `reuse-initial.log` (full current TauCeti/Mathlib statements and names,
private declarations, local related PR refs, and the public PR's current findings).

## 1. Radius-r ball API

### `TauCeti/Geometry/Manifold/Instances/OpenBall/Diffeomorph.lean`, namespace `TauCeti`

Public, with `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`:

- `ballDiffeomorph {r : ℝ} (hr : 0 < r) :
  E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ballOpens E r`.
  Its body is exactly `(unitBallDiffeomorph E).symm.trans` of the restriction of
  `Diffeomorph.smulAdd ∞ r 0 hr.ne'`, using `Diffeomorph.subtype` from
  `unitBallOpens E` to `ballOpens E r`.
- `@[simp] coe_ballDiffeomorph_apply {r : ℝ} (hr : 0 < r) (x : E) :
  (ballDiffeomorph hr x : E) = OpenPartialHomeomorph.univBall 0 r x`.
  The proof uses the actual trans/subtype/smulAdd/unitBallDiffeomorph equations and
  `OpenPartialHomeomorph.univBall_apply`.

`doubleBallDiffeomorph` is the pre-scaling by `(√3)⁻¹` followed by
`ballDiffeomorph (r := 2) two_pos`; all its characteristic equations stay.

No new aliases for surjectivity, embedding, open embedding or local diffeomorphism:
genuine consumers use `(ballDiffeomorph hr).surjective`,
`(ballDiffeomorph hr).toHomeomorph.isOpenEmbedding`, and
`(ballDiffeomorph hr).isLocalDiffeomorph`. This avoids declarations that merely rename
fields of the bundled diffeomorphism.

### `TauCeti/Analysis/Normed/Module/Ball/Homeomorph.lean`

This file keeps its non-manifold imports. The complete `univBallToOpenBall` layer and the
private `norm_univBallToOpenBall_common` conjunction are deleted.

Public, in namespace `TauCeti`:

- `unitBallParameter_def (R : ℝ) : unitBallParameter R = (√(R ^ 2 - 1))⁻¹ := (rfl)`.
- `unitBallParameter_sq_mul {R : ℝ} (hR : 1 < R) :
  (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1`, renamed from the private `_aux` form.
- `unitBallParameter`, `unitBallParameter_pos`, private `sq_sub_one_pos`, and private
  `unitBallParameter_mul_sqrt_aux` remain; no body is exposed.

Public, in namespace `OpenPartialHomeomorph`, only with
`[NormedAddCommGroup E] [NormedSpace ℝ E]` (no inner product):

- `norm_univBall {r : ℝ} (hr : 0 < r) (x : E) :
  ‖univBall (0 : E) r x‖ = r * ‖x‖ / √(1 + ‖x‖ ^ 2)`.
- `norm_univBall_lt_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
  ‖univBall (0 : E) R x‖ < 1 ↔ ‖x‖ < TauCeti.unitBallParameter R`.
- `norm_univBall_eq_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
  ‖univBall (0 : E) R x‖ = 1 ↔ ‖x‖ = TauCeti.unitBallParameter R`.
- `univBall_image_sphere {R : ℝ} (hR : 1 < R) :
  univBall (0 : E) R '' Metric.sphere 0 (TauCeti.unitBallParameter R) =
    Metric.sphere 0 1`.

The radius argument is explicit in the displayed terms; proofs may use
`zero_lt_one.trans hR` where the positive-radius theorem requires it. The norm criteria
inline the named positivity/identity facts rather than rebuilding a conjunction.

### Deleted/renamed consumers

- `univBallToOpenBall hr` -> `ballDiffeomorph hr` (no compatibility alias).
- `coe_univBallToOpenBall` -> `coe_ballDiffeomorph_apply`.
- `surjective_univBallToOpenBall` -> `(ballDiffeomorph _).surjective`.
- `isEmbedding_univBallToOpenBall` -> the bundled diffeomorphism's homeomorphism embedding.
- `isOpenEmbedding_univBallToOpenBall` ->
  `(ballDiffeomorph _).toHomeomorph.isOpenEmbedding`.
- `isLocalDiffeomorph_univBallToOpenBall` -> `(ballDiffeomorph _).isLocalDiffeomorph`.
- `norm_coe_univBallToOpenBall` -> `OpenPartialHomeomorph.norm_univBall`.
- `norm_univBallToOpenBall_lt_one_iff` -> `OpenPartialHomeomorph.norm_univBall_lt_one_iff`.
- `norm_univBallToOpenBall_eq_one_iff` -> `OpenPartialHomeomorph.norm_univBall_eq_one_iff`.
- `univBallToOpenBall_image_sphere` -> `OpenPartialHomeomorph.univBall_image_sphere`.
- `unitBallParameter_sq_mul_aux` -> `unitBallParameter_sq_mul`.
- Private bounded-time criterion becomes
  `norm_ballDiffeomorph_exp_unitBallParameter_smul_lt_one_iff`.

`Geometry/Manifold/LocalDiffeomorph/Ball.lean` is deleted, and its import is removed.
`BoundedBallExterior.lean` imports `Instances/OpenBall/Diffeomorph.lean` instead.

## 2. Bounded-image public interface

In `Boundary/BoundedBallExterior.lean`, namespace `TauCeti.SmoothEmbedding`, general
`Images` section (`n`, not `m + 1`), all public:

The four objects `imageOpenUnitBall`, `imageUnitSphere`, `imageClosedUnitBall`, and
`boundedBallExterior` are unexposed `def`s (not `abbrev`s), each with a named `_def` equation.
The `_def` equations are deliberately not simp rules; the pointwise membership rules are the
simp-normal public interface, so external bare `simp` does not unfold the bodies first.

- `mem_imageUnitSphere_iff (e) (z) : e z ∈ imageUnitSphere e ↔ ‖(z : 𝔼)‖ = 1`.
- `mem_imageClosedUnitBall_iff (e) (z) : e z ∈ imageClosedUnitBall e ↔ ‖(z : 𝔼)‖ ≤ 1`.
- `mem_boundedBallExterior_iff (e) (z) : e z ∈ boundedBallExterior e ↔ 1 ≤ ‖(z : 𝔼)‖`.

Each uses `e.isEmbedding.injective.mem_set_image`; the exterior proof also uses
`mem_imageOpenUnitBall_iff` and `not_lt`. They are `@[simp]` alongside the open-ball rule.

Move `imageClosedUnitBall_eq_range` and `isCompact_imageClosedUnitBall` unchanged in name
to this section, retaining `(hR : 1 < R)` and generalizing only the dimension.

## 3. General bicollar-side boundary API

In `Boundary/BicollarSide.lean`, namespace `TauCeti.IsBicollar`, under the existing
charted-space variables and `k : WithTop ℕ∞`:

Private helpers:

- `invFunOn_sideBoundary [Nonempty N] (hb : IsBicollar f b) (hC) (hCo)
  (x : (𝓡∂ (n + 1)).boundary C) {y : N} (hy : f y = (x : M)) :
  Function.invFunOn b univ (x : M) = (y, 0)`.
  No manifold or smoothness hypotheses and no existential/`Classical.choose` statement.
- `contMDiff_invFunOn_sideBoundary [Nonempty N] [IsManifold (𝓡 (n + 1)) k M]
  [IsManifold (𝓡 n) k N] (hb) (hbd : IsLocalDiffeomorph ... k b) (hC) (hCo)`:
  smoothness of the first component of `Function.invFunOn b univ` on the side boundary.

Public:

- `sideBoundaryDiffeomorph [Nonempty N] [IsManifold (𝓡 (n + 1)) k M]
  [IsManifold (𝓡 n) k N] (hb : IsBicollar f b) (hbd) (hC) (hCo) :
  (𝓡∂ (n + 1)).boundary C ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ N` for the `sideChartedSpace` instance.
  Forward: `(Function.invFunOn b univ (x : M)).1`. Inverse: the zero-slice/radial
  inclusion `Set.codRestrict f C ...`, viewed in the boundary subtype.
- `@[simp] coe_sideBoundaryDiffeomorph_symm_apply ... (y : N) :
  ((hb.sideBoundaryDiffeomorph hbd hC hCo).symm y : M) = f y`.
- `apply_sideBoundaryDiffeomorph ... :
  ∀ x, f (hb.sideBoundaryDiffeomorph hbd hC hCo x) = (x : M)`.

`Nonempty N` is needed by `Function.invFunOn`; `IsBicollar` supplies openness/injectivity.
No T2, finite-dimensional, extra positivity, separate smoothness, or `k ≤ ∞` hypothesis is
added to the general construction. The two concrete sphere constructions have `Nonempty`.

The proof reuses `boundary_sideChartedSpace`, `contMDiff_subtypeVal_sideChartedSpace`,
`contMDiff_codRestrict_zero`, `contMDiff_subtypeVal_boundary`,
`IsLocalDiffeomorphOn.contMDiffOn_invFunOn`, and `Set.invFunOn` inverse laws. It adds no
collar-neighbourhood, independence, gluing, GT3.2.14, §3.3, or Roadmap#285 declaration.

## 4. Derived exterior APIs

### `Boundary/BallExterior.lean`

`ballExteriorBoundaryDiffeomorph` keeps its public signature and is exactly the general
`sideBoundaryDiffeomorph` for `hφ.isBicollar_sphereBicollar hr`,
`isLocalDiffeomorph_sphereBicollar hφd hk hr.ne'`, and the existing side proofs.
The two sphere-specific private inverse/smoothness lemmas are deleted. The two public
computation lemmas are derived from the general rules. The forward-rule docstring says
that the radial embedding of the forward image is the original boundary point.

### `Boundary/BoundedBallExterior.lean`

Public in namespace `TauCeti.SmoothEmbedding`, in the existing successor-dimension
`SuccChartedExterior` section with `[NeZero (m + 1)]`, `hR`, `1 ≤ k`, `k ≤ ∞`, and `e`:

- `boundedBallExteriorBoundaryDiffeomorph` for the public charted-space instance:
  `(𝓡∂ (m + 1)).boundary (boundedBallExterior e) ≃ₘ^k⟮𝓡 m, 𝓡 m⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`.
  Its proof applies the general side construction to `isBicollar_boundedRadialBicollar` and
  `isLocalDiffeomorph_boundedRadialBicollar`.
- `coe_boundedBallExteriorBoundaryDiffeomorph_symm_apply`: coercion of the inverse at `u`
  is `e (ballDiffeomorph (zero_lt_one.trans hR)
    (unitBallParameter R • (u : EuclideanSpace ℝ (Fin (m + 1)))))`.
- `apply_boundedBallExteriorBoundaryDiffeomorph`: that radial embedding of the forward
  image of every boundary point is the original point.

Implementation refinement: an attempted arbitrary-`n`/`n - 1` wrapper needed dependent chart
instances and produced exactly the transport fragility forbidden by the task. It was discarded,
not patched with equality transport. The bounded radial bicollar is already successor-indexed,
so this is its canonical short derivation. The separately requested `imageClosedUnitBall_eq_range`
and `isCompact_imageClosedUnitBall` are in the fully general `Images` section for every `n`.

`boundedRadialBicollar`, `boundedRadialZeroSlice`, their range/evaluation rules and the
private time criterion use `ballDiffeomorph`; `range_boundedRadialZeroSlice` transports
`OpenPartialHomeomorph.univBall_image_sphere` through `coe_ballDiffeomorph_apply` and
`Set.image_val_injective`, rather than recreating radial plumbing.

## 5. Documentation and external consumers

Update both affected module overviews and declaration lists, including the general side
construction first. Rewrite `boundedBallExteriorChartedSpace` as the half-space charted
structure on the complement of the embedded open unit ball, with bounded-radial collar
charts on the embedded unit sphere and ambient manifold charts elsewhere. The bounded
module docstring explains deletion of a ball for connected-sum constructions and contrasts
the bounded source with `ballExterior` for open embeddings of all Euclidean space. List
charted-space, manifold, boundary, interior, subtype-inclusion and boundary-diffeomorphism
results, without roadmap/status prose.

External consumers stay in this directory, never under `TauCeti/`:

- `RadiusBallConsumer.lean`: ordinary imports; bare-`simp` radius computation and parameter
  definition, the square identity, and bundled surjective/open-embedding/local-diffeo APIs.
- `BoundedConsumer.lean`: bare-`simp` open-ball/sphere/closed-ball/exterior membership,
  arbitrary-dimension closed-ball range/compactness types, and bounded boundary rules.
- `SideBoundaryConsumer.lean`: general side forward/inverse rules and both the
  whole-space and bounded ball-exterior derivations.

Every declaration above has a concrete consumer; no placeholder, `sorry`, `native_decide`,
new axiom, `set_option`, `nolint`, `eqToHom`/HEq transport, or library test file is planned.
