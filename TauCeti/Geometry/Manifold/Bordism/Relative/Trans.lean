/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Basic
import TauCeti.Geometry.Manifold.Bordism.Relative.Cylinder
import TauCeti.Geometry.Manifold.Bordism.Relative.End
import TauCeti.Geometry.Manifold.Bordism.Relative.Sublevel
import TauCeti.Geometry.Manifold.Boundary.Collar.Extend
import TauCeti.Geometry.Manifold.Boundary.Collar.Retain
import TauCeti.Geometry.Manifold.Gluing.Boundary.RegularValue
import TauCeti.Geometry.Manifold.SmoothEmbedding.CodimensionZero

/-!
# Relative bordism is an equivalence relation

Two relative bordisms `W` from `s` to `t` and `W'` from `s` to `t'` can be glued along `s.M`, a part
of codimension zero of the boundaries of both, which may have a boundary itself
(`TauCeti.RelBordism.nonempty_glue`). So relative bordism is transitive, and with the rounded
cylinder it is an equivalence relation (`TauCeti.RelBordant.equivalence`).

## Implementation notes

The corner along `∂(s.M)` is avoided. Delete from `W` and `W'` all boundary points outside the
interior of `s.M` (`TauCeti.retainBoundary`) and glue the rest along the interior of `s.M`
(`TauCeti.BoundaryPushout`). The result is an open manifold without boundary. The functions of the
two gluing ends (`TauCeti.RelBordism.GluingEnd`) define a function `f` on it, and the glued bordism
is the compact sublevel `{f ≤ 0}` at a regular value.

## Main definitions

* `TauCeti.RelBordant s t`: there is a relative bordism from `s` to `t`.
* `TauCeti.RelBordant.setoid`: the relation as a setoid.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I, §4.
-/

open CategoryTheory.Limits Function Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace BoundaryPushout

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}

/-! ### The boundary pushed into the interior -/

section Pushed

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  (C : SmoothCollar n ∞ W) (B : Opens ↥((𝓡∂ (n + 1)).boundary W))

private theorem collar_mem_interior (z : ↥((𝓡∂ (n + 1)).boundary W)) {q : normalIioOpens 1}
    (hq : (q : EuclideanHalfSpace 1).val 0 ≠ 0) :
    ∃ h : C (z, q) ∈ retainBoundary B,
      (⟨C (z, q), h⟩ : retainBoundary B) ∈ (𝓡∂ (n + 1)).interior (retainBoundary B) := by
  have h := (C.apply_mem_interior_iff (z, q)).2 hq
  exact ⟨mem_retainBoundary_of_mem_interior h,
    (𝓡∂ (n + 1)).isInteriorPoint_iff_isInteriorPoint_val.2 h⟩

/-- The point of depth `q` over `z`, in the interior of `retainBoundary B`. -/
private noncomputable def pushed (q : normalIioOpens 1)
    (hq : (q : EuclideanHalfSpace 1).val 0 ≠ 0) (z : ↥((𝓡∂ (n + 1)).boundary W)) :
    ↥((𝓡∂ (n + 1)).interior (retainBoundary B)) :=
  ⟨⟨C (z, q), (collar_mem_interior C B z hq).choose⟩, (collar_mem_interior C B z hq).choose_spec⟩

private theorem coe_pushed (q : normalIioOpens 1) (hq : (q : EuclideanHalfSpace 1).val 0 ≠ 0)
    (z : ↥((𝓡∂ (n + 1)).boundary W)) :
    ((pushed C B q hq z : retainBoundary B) : W) = C (z, q) := rfl

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-- The boundary pushed to positive depth, followed by a local diffeomorphism, is an immersion. -/
private theorem contMDiff_comp_pushed (q : normalIioOpens 1)
    (hq : (q : EuclideanHalfSpace 1).val 0 ≠ 0) {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Q]
    {j : ↥((𝓡∂ (n + 1)).interior (retainBoundary B)) → Q}
    (hj : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ j) :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (j ∘ pushed C B q hq) ∧
      ∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (j ∘ pushed C B q hq) z) := by
  have hv : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡∂ (n + 1)) ∞ (Subtype.val ∘ Subtype.val :
      ↥((𝓡∂ (n + 1)).interior (retainBoundary B)) → W) := fun p ↦
    ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior p).comp
      (hg := isLocalDiffeomorph_subtype_val _)
  have hc : Continuous (pushed C B q hq) :=
    ((C.continuous.comp (by fun_prop : Continuous fun z ↦ (z, q))).subtype_mk _).subtype_mk _
  obtain ⟨hs, hi⟩ := C.contMDiff_lift_slice q hv hc fun _ ↦ rfl
  refine ⟨hj.contMDiff.comp hs, fun z ↦ ?_⟩
  rw [mfderiv_comp z ((hj _).contMDiffAt.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  exact ((hj _).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hi z)

end Pushed

/-! ### The seam of a relative bordism -/

namespace RelBordism

section Seam

variable {s t t' : RelBordismCycle.{u} n X A} (b : RelBordism s t) (b' : RelBordism s t')

/-- The interior of the first cycle, as an open subset of the boundary. -/
private noncomputable def seam : Opens ↥((𝓡∂ (n + 1)).boundary b.W) :=
  haveI := isManifold_boundary (n := n) (k := ∞) b.W
  (b.isSmoothEmbedding_incl_inl.isLocalDiffeomorph_comp_subtypeVal_interior (by simp) rfl).image

/-- The interior of the first cycle is the boundary of the open manifold in which only this part of
the boundary is retained. -/
private noncomputable def seamDiffeomorph :
    (borderedModel n).interior s.M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (retainBoundary b.seam)) :=
  haveI := isManifold_boundary (n := n) (k := ∞) b.W
  (b.isSmoothEmbedding_incl_inl.interiorDiffeomorph (by simp) rfl).trans
    (retainBoundaryDiffeomorph ∞ b.seam).symm

private theorem coe_retainBoundaryDiffeomorph_seamDiffeomorph
    (y : (borderedModel n).interior s.M) :
    ((retainBoundaryDiffeomorph ∞ b.seam (b.seamDiffeomorph y) : b.seam) :
      ↥((𝓡∂ (n + 1)).boundary b.W)) = b.incl (.inl y) := by
  have := isManifold_boundary (n := n) (k := ∞) b.W
  refine (congrArg Subtype.val ((retainBoundaryDiffeomorph ∞ b.seam).apply_symm_apply _)).trans ?_
  exact IsSmoothEmbedding.coe_interiorDiffeomorph_apply _ _ _ y

private theorem coe_seamDiffeomorph (y : (borderedModel n).interior s.M) :
    ((b.seamDiffeomorph y : retainBoundary b.seam) : b.W) = b.incl (.inl y) := by
  rw [← coe_retainBoundaryDiffeomorph_apply (k := ∞),
    coe_retainBoundaryDiffeomorph_seamDiffeomorph]

/-- The identification of the two seams. -/
private noncomputable def seamGlue :
    ↥((𝓡∂ (n + 1)).boundary (retainBoundary b.seam)) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      ↥((𝓡∂ (n + 1)).boundary (retainBoundary b'.seam)) :=
  b.seamDiffeomorph.symm.trans b'.seamDiffeomorph

variable {b} {α : s.M → ℝ} {r : s.M → s.M} (E : b.GluingEnd α r)

/-- On the collar of the seam, the function of a gluing end is a function of `α` and the depth. -/
private theorem GluingEnd.f_retain (y : (borderedModel n).interior s.M) (q : normalIioOpens 1) :
    E.f (E.collar.retain b.seam (b.seamDiffeomorph y, q) : retainBoundary b.seam) =
      endProfile (α y) ((q : EuclideanHalfSpace 1).val 0) := by
  rw [SmoothCollar.coe_retain_apply, coe_retainBoundaryDiffeomorph_seamDiffeomorph,
    E.f_collar_inl]

private theorem GluingEnd.contMDiff_f_subtypeVal : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
    (E.f ∘ (Subtype.val : retainBoundary b.seam → b.W)) :=
  E.contMDiff_f.comp contMDiff_subtypeVal

private theorem GluingEnd.isRegularPoint_f_subtypeVal (w : retainBoundary b.seam)
    (hw : w ∈ (𝓡∂ (n + 1)).interior (retainBoundary b.seam)) (h0 : E.f w = 0) :
    IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) (E.f ∘ (Subtype.val : retainBoundary b.seam → b.W)) w := by
  rw [(isLocalDiffeomorph_subtype_val (I := 𝓡∂ (n + 1)) (n := ∞) w).isRegularPoint_comp_iff
    (by simp)]
  refine E.isRegularPoint_f w ?_ h0
  rw [← ModelWithCorners.compl_interior]
  exact not_not.2 ((𝓡∂ (n + 1)).isInteriorPoint_iff_isInteriorPoint_val.1 hw)

/-- The part of the open manifold where the function of a gluing end is nonpositive is compact. -/
private theorem GluingEnd.isCompact_preimage :
    IsCompact {w : retainBoundary b.seam | E.f w ≤ 0} := by
  refine IsInducing.subtypeVal.isCompact_preimage' (K := {w | E.f w ≤ 0})
    (isClosed_le E.contMDiff_f.continuous continuous_const).isCompact fun w hw ↦ ⟨⟨w, ?_⟩, rfl⟩
  refine mem_retainBoundary_iff.2 fun hw' ↦ ?_
  obtain ⟨y, hy, h⟩ := E.exists_of_f_nonpos ⟨w, hw'⟩ hw
  exact ⟨⟨y, hy⟩, h⟩

variable {b'} (E' : b'.GluingEnd α r)

/-- **The glued function.** The functions of two gluing ends define a smooth function with regular
value `0` on the open glued manifold. -/
private theorem exists_glued_function (hα : ContMDiff (borderedModel n) 𝓘(ℝ) ∞ α)
    (hα1 : IsRegularValue (borderedModel n) 𝓘(ℝ) α 1) :
    letI := BoundaryPushout.chartedSpace (E.collar.retain b.seam) (E'.collar.retain b'.seam)
      (b.seamGlue b')
    ∃ f : BoundaryPushout (b.seamGlue b').toHomeomorph → ℝ, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f ∧
      (∀ x, f (pushout.inl (seamInl _) (seamInr (b.seamGlue b').toHomeomorph) x) = E.f x) ∧
      (∀ y, f (pushout.inr (seamInl _) (seamInr (b.seamGlue b').toHomeomorph) y) = E'.f y) ∧
      IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) f 0 := by
  have hv := (borderedModel n).isLocalDiffeomorph_subtypeVal_interior (M := s.M) (n := ∞)
  -- the function `α` on the seam
  let a (x : ↥((𝓡∂ (n + 1)).boundary (retainBoundary b.seam))) : ℝ := α (b.seamDiffeomorph.symm x)
  have ha : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ a :=
    hα.comp (hv.contMDiff.comp b.seamDiffeomorph.symm.contMDiff)
  let g (p : ↥((𝓡∂ (n + 1)).boundary (retainBoundary b.seam)) × signedDepth) : ℝ :=
    endProfile (a p.1) p.2
  have hg : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g :=
    ContMDiff.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (g := fun q : ℝ × ℝ ↦ endProfile q.1 q.2)
      (f := fun p : ↥((𝓡∂ (n + 1)).boundary (retainBoundary b.seam)) × signedDepth ↦
        (a p.1, (p.2 : ℝ))) contDiff_endProfile.contMDiff
      (ContMDiff.prodMk_space (ha.comp contMDiff_fst) (contMDiff_subtypeVal.comp contMDiff_snd))
  refine exists_contMDiff_isRegularValue _ _ _ (by simp) (g := g) E.contMDiff_f_subtypeVal
    E'.contMDiff_f_subtypeVal hg (fun x t ht ↦ ?_) (fun x t ht ↦ ?_) E.isRegularPoint_f_subtypeVal
    E'.isRegularPoint_f_subtypeVal fun x t ht h ↦ ?_
  · obtain ⟨y, rfl⟩ : ∃ y, b.seamDiffeomorph y = x := b.seamDiffeomorph.surjective x
    refine (E.f_retain y _).trans ?_
    simp [g, a, normalRay_coe_apply, max_eq_left ht]
  · obtain ⟨y, rfl⟩ : ∃ y, b.seamDiffeomorph y = x := b.seamDiffeomorph.surjective x
    have he : b.seamGlue b' (b.seamDiffeomorph y) = b'.seamDiffeomorph y := by
      simp [seamGlue]
    rw [he]
    refine (E'.f_retain y _).trans ?_
    simp [g, a, normalRay_coe_apply, max_eq_left (neg_nonneg.2 ht), endProfile_neg]
  · have h1 (x) : g (x, t) = 1 - a x := by simp [g, ht]
    refine IsRegularPoint.of_comp (K := 𝓡 n) (g := fun x ↦ (x, t)) (p := x) ?_
      (hg.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const).contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    have ha1 : α (b.seamDiffeomorph.symm x) = 1 := by linarith [(h1 x).symm.trans h]
    have hsub : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ 1 - t) (a x) := by
      rw [isRegularPoint_iff_surjective_fderiv]
      exact fun v ↦ ⟨-v, by simp⟩
    refine (IsRegularPoint.comp hsub ?_).congr_of_eventuallyEq (.of_forall h1)
    refine IsRegularPoint.comp (g := Subtype.val ∘ b.seamDiffeomorph.symm)
      (hα1.isRegularPoint ha1) ?_
    exact ((b.seamDiffeomorph.symm.isLocalDiffeomorph x).comp (hg := hv _)).isRegularPoint (by simp)

/-- The second cycle, pushed to depth `1 / 4`, in the interior of the open manifold. -/
private noncomputable def GluingEnd.push (z : ↥((𝓡∂ (n + 1)).boundary b.W)) :
    ↥((𝓡∂ (n + 1)).interior (retainBoundary b.seam)) :=
  pushed E.collar b.seam depthQuarter (by rw [val_zero_depthQuarter]; norm_num) z

private theorem GluingEnd.coe_push (z : ↥((𝓡∂ (n + 1)).boundary b.W)) :
    ((E.push z : retainBoundary b.seam) : b.W) = E.collar (z, depthQuarter) :=
  coe_pushed _ _ _ _ z

private theorem GluingEnd.injective_push : Injective E.push := fun z z' h ↦ by
  have h' := congrArg (fun w ↦ (w.val.val : b.W)) h
  simp only [coe_push] at h'
  exact congrArg Prod.fst (E.collar.injective h')

/-- The second cycles of both relative bordisms, pushed into the interiors, in the open glued
manifold. -/
private noncomputable def gluedEnds : ↥((𝓡∂ (n + 1)).boundary b.W) ⊕ ↥((𝓡∂ (n + 1)).boundary b'.W) →
    BoundaryPushout (b.seamGlue b').toHomeomorph :=
  Sum.elim (((𝓡∂ (n + 1)).interior (retainBoundary b.seam)).domRestrict
      (pushout.inl (seamInl _) (seamInr (b.seamGlue b').toHomeomorph)) ∘ E.push)
    (((𝓡∂ (n + 1)).interior (retainBoundary b'.seam)).domRestrict
      (pushout.inr (seamInl _) (seamInr (b.seamGlue b').toHomeomorph)) ∘ E'.push)

private theorem injective_gluedEnds : Injective (gluedEnds E E') := by
  refine Injective.sumElim ((isOpenEmbedding_inl_interior _).injective.comp E.injective_push)
    ((isOpenEmbedding_inr_interior _).injective.comp E'.injective_push) fun z z' h ↦ ?_
  obtain ⟨hz, -⟩ := (inl_eq_inr_iff _).1 h
  exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1))).ne_of_mem
    (E.push z).property hz rfl

private theorem contMDiff_gluedEnds :
    letI := BoundaryPushout.chartedSpace (E.collar.retain b.seam) (E'.collar.retain b'.seam)
      (b.seamGlue b')
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (gluedEnds E E') ∧
      ∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (gluedEnds E E') z) := by
  let := BoundaryPushout.chartedSpace (E.collar.retain b.seam) (E'.collar.retain b'.seam)
    (b.seamGlue b')
  have h := contMDiff_comp_pushed E.collar b.seam depthQuarter
    (by rw [val_zero_depthQuarter]; norm_num)
    (isLocalDiffeomorph_inl_interior (E.collar.retain b.seam) (E'.collar.retain b'.seam)
      (b.seamGlue b'))
  have h' := contMDiff_comp_pushed E'.collar b'.seam depthQuarter
    (by rw [val_zero_depthQuarter]; norm_num)
    (isLocalDiffeomorph_inr_interior (E.collar.retain b.seam) (E'.collar.retain b'.seam)
      (b.seamGlue b'))
  refine ⟨h.1.sumElim h'.1, ?_⟩
  rintro (z | z)
  · exact ((isLocalDiffeomorph_sumInl (n := ∞) z).injective_mfderiv_comp_iff (by simp)).1 (h.2 z)
  · exact ((isLocalDiffeomorph_sumInr (n := ∞) z).injective_mfderiv_comp_iff (by simp)).1 (h'.2 z)

/-- The glued map to `X`. -/
private theorem exists_glued_map :
    ∃ F : C(BoundaryPushout (b.seamGlue b').toHomeomorph, X),
      (∀ x, F (pushout.inl (seamInl _) (seamInr (b.seamGlue b').toHomeomorph) x) = E.F x) ∧
      ∀ y, F (pushout.inr (seamInl _) (seamInr (b.seamGlue b').toHomeomorph) y) = E'.F y := by
  refine ⟨desc _ (E.F.comp (.subtypeVal _)) (E'.F.comp (.subtypeVal _)) fun x ↦ ?_,
    desc_inl _ _ _ _, desc_inr _ _ _ _⟩
  obtain ⟨y, rfl⟩ : ∃ y, b.seamDiffeomorph y = x := b.seamDiffeomorph.surjective x
  have he : (b.seamGlue b').toHomeomorph (b.seamDiffeomorph y) = b'.seamDiffeomorph y := by
    simp [seamGlue]
  rw [he]
  refine (congrArg E.F (coe_seamDiffeomorph b y)).trans ((E.F_inl y).trans ?_)
  exact (E'.F_inl y).symm.trans (congrArg E'.F (coe_seamDiffeomorph b' y)).symm

end Seam

public section

variable {s t t' : RelBordismCycle.{u} n X A}

/-- **Gluing.** Relative bordisms from `s` to `t` and from `s` to `t'` can be glued along `s`. -/
theorem nonempty_glue (b : RelBordism s t) (b' : RelBordism s t') : Nonempty (RelBordism t t') := by
  obtain ⟨α, R, hαs, hα0, hα1, hα, hR0, hRb, hR1⟩ := s.exists_depth_push
  obtain ⟨E⟩ := b.nonempty_gluingEnd hαs hα0 hα hR0 hRb hR1
  obtain ⟨E'⟩ := b'.nonempty_gluingEnd hαs hα0 hα hR0 hRb hR1
  obtain ⟨f, hf, hfl, hfr, hreg⟩ := exists_glued_function E E' hαs hα1
  obtain ⟨F, hFl, hFr⟩ := exists_glued_map E E'
  let := BoundaryPushout.chartedSpace (E.collar.retain b.seam) (E'.collar.retain b'.seam)
    (b.seamGlue b')
  have := BoundaryPushout.isManifold (E.collar.retain b.seam) (E'.collar.retain b'.seam)
    (b.seamGlue b')
  have := isManifold_boundary (n := n) (k := ∞) b.W
  have := isManifold_boundary (n := n) (k := ∞) b'.W
  have hc : IsCompact {p | f p ≤ 0} := by
    refine ((E.isCompact_preimage.image (isClosedEmbedding_inl _).continuous).union
      (E'.isCompact_preimage.image (isClosedEmbedding_inr _).continuous)).of_isClosed_subset
      (isClosed_le hf.continuous continuous_const) fun p hp ↦ ?_
    induction p with
    | hl x => exact .inl ⟨x, (hfl x).symm.trans_le hp, rfl⟩
    | hr y => exact .inr ⟨y, (hfr y).symm.trans_le hp, rfl⟩
  have hι := t.isSmoothEmbedding_sumMap t' b.isSmoothEmbedding_incl_inr
    b'.isSmoothEmbedding_incl_inr
  refine nonempty_of_sublevel (by simp) hf hreg hc hι (contMDiff_gluedEnds E E').1
    (contMDiff_gluedEnds E E').2 ((injective_gluedEnds E E').comp hι.isEmbedding.injective) ?_
    (F.comp (.subtypeVal _)) ?_ ?_
  · rintro (y | y)
    · rw [Sum.map_inl, nhds_inl, Filter.eventually_map]
      filter_upwards [E.f_collar_inr y] with z hz
      exact (hfl _).trans ((congrArg E.f (E.coe_push z)).trans hz)
    · rw [Sum.map_inr, nhds_inr, Filter.eventually_map]
      filter_upwards [E'.f_collar_inr y] with z hz
      exact (hfr _).trans ((congrArg E'.f (E'.coe_push z)).trans hz)
  · rintro (y | y) _
    · exact (hFl _).trans ((congrArg E.F (E.coe_push _)).trans (E.F_collar_inr y))
    · exact (hFr _).trans ((congrArg E'.F (E'.coe_push _)).trans (E'.F_collar_inr y))
  · intro p hp hp'
    induction p with
    | hl x =>
      refine mem_of_eq_of_mem (hFl x) (E.F_mem x ((hfl x).symm.trans hp)
        fun y h ↦ hp' ⟨.inl y, ?_⟩)
      exact congrArg (pushout.inl (seamInl _) (seamInr (b.seamGlue b').toHomeomorph))
        (Subtype.ext ((E.coe_push _).trans h))
    | hr x =>
      refine mem_of_eq_of_mem (hFr x) (E'.F_mem x ((hfr x).symm.trans hp)
        fun y h ↦ hp' ⟨.inr y, ?_⟩)
      exact congrArg (pushout.inr (seamInl _) (seamInr (b.seamGlue b').toHomeomorph))
        (Subtype.ext ((E'.coe_push _).trans h))

end

end RelBordism

public section

/-! ### The relation -/

/-- Two relative cycles are **relatively bordant** if there is a relative bordism between them. -/
def RelBordant (s t : RelBordismCycle.{u} n X A) : Prop := Nonempty (RelBordism s t)

variable {Y : Type w} [TopologicalSpace Y] {B : Set Y} {s t s' t' : RelBordismCycle.{u} n X A}

/-- Two relative cycles are relatively bordant exactly when there is a relative bordism between
them. -/
theorem relBordant_iff : RelBordant s t ↔ Nonempty (RelBordism s t) := (Iff.rfl)

/-- A relative bordism shows that its two relative cycles are relatively bordant. -/
theorem RelBordism.relBordant (b : RelBordism s t) : RelBordant s t := ⟨b⟩

namespace RelBordant

/-- Every relative cycle is relatively bordant to itself. -/
@[refl] protected theorem refl (s : RelBordismCycle.{u} n X A) : RelBordant s s :=
  RelBordism.nonempty_refl s

/-- Being relatively bordant is a symmetric relation. -/
@[symm] protected theorem symm (h : RelBordant s t) : RelBordant t s :=
  h.elim fun b ↦ b.symm.relBordant

/-- **Being relatively bordant is a transitive relation.** -/
@[trans] protected theorem trans {r : RelBordismCycle.{u} n X A} (h : RelBordant r s)
    (h' : RelBordant s t) : RelBordant r t :=
  h.elim fun b ↦ h'.elim fun b' ↦ b.symm.nonempty_glue b'

variable (n X A) in
/-- **Being relatively bordant is an equivalence relation** on the relative cycles of `(X, A)`. -/
theorem equivalence : Equivalence (RelBordant (n := n) (X := X) (A := A)) :=
  ⟨.refl, .symm, .trans⟩

variable (n X A) in
/-- The equivalence relation of being relatively bordant, on the relative cycles of `(X, A)`. -/
@[instance_reducible]
def setoid : Setoid (RelBordismCycle.{u} n X A) := ⟨RelBordant, equivalence n X A⟩

/-- The relation of `RelBordant.setoid` is that of being relatively bordant. -/
@[simp] theorem setoid_r_iff : (setoid n X A).r s t ↔ RelBordant s t := (Iff.rfl)

/-- Disjoint unions of relatively bordant relative cycles are relatively bordant. -/
protected theorem sum (h : RelBordant s t) (h' : RelBordant s' t') :
    RelBordant (s.sum s') (t.sum t') :=
  h.elim fun b ↦ h'.elim fun b' ↦ (b.sum b').relBordant

/-- The images of relatively bordant relative cycles under a map of pairs are relatively
bordant. -/
protected theorem map (g : C(X, Y)) (hg : MapsTo g A B) (h : RelBordant s t) :
    RelBordant (s.map g hg) (t.map g hg) :=
  h.elim fun b ↦ (b.map g hg).relBordant

end RelBordant

end

end TauCeti
