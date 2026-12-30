/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Transparent
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Verlinde
public import TauCeti.CategoryTheory.Monoidal.Braided.TransparentCenter
import TauCeti.CategoryTheory.Monoidal.Center.Average
import TauCeti.CategoryTheory.Monoidal.Center.BraidedLift

/-!
# A braided fusion category without transparent simple objects is modular

Let `C` be a braided spherical fusion category over an algebraically closed field `k`, with
S-matrix `S`, dimensions `d` and global dimension `D`. This file proves that `S` is invertible if
and only if `D ≠ 0` and the tensor unit is the only transparent simple object. In characteristic
zero `D ≠ 0` always holds, so `C` is modular exactly when its transparent centre has no simple
object besides the unit.

The main step is that a simple object `S_b` with `(S *ᵥ d)_b ≠ 0` is transparent.
Encircling an object `X` by all simple objects, weighted by their dimensions, gives the endomorphism
`E = ∑ S, d_S • tr_S (β_(S, X) ≫ β_(X, S))` of `X`. It satisfies the handle slide
`E ▷ U ≫ β_(X, U) = β_(U, X)⁻¹ ≫ U ◁ E` for every `U`, because it is the average of `𝟙 X`
(`CategoryTheory.Center.averageHom`) from `X` with the reverse braiding to `X` with the braiding as
half-braiding. If `X = S_b` is simple then `E` is the scalar `(S *ᵥ d)_b / d_b`, and if this is not
zero, the two braidings agree. So if only the unit is transparent, then `S *ᵥ d` is `D` times the
basis vector of the unit, hence `S ^ 2 = D • E'` with the duality matrix `E'`, and `S` is invertible
as soon as `D ≠ 0`. No unitarity or positivity of dimensions is used.

## Main declarations

* `TauCeti.sum_rightDim_smul_leftPartialTrace_whiskerRight_comp_braiding`: the handle slide;
* `TauCeti.transparentCenter_repr_of_sMatrix_mulVec_simpleDim_ne_zero`: a simple class `b` with
  `(S *ᵥ d)_b ≠ 0` is transparent;
* `TauCeti.transparentCenter_repr_iff_forall_sMatrix_eq`: if `D ≠ 0`, a simple class `b` is
  transparent if and only if `S_bj = d_b * d_j` for all `j`;
* `TauCeti.isUnit_sMatrix_iff_globalDim_ne_zero_and_forall_transparent`: `S` is invertible if and
  only if `D ≠ 0` and every transparent simple object is isomorphic to the unit;
* `TauCeti.isUnit_sMatrix_iff_forall_transparent`: the case of characteristic zero.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20, especially
  Theorem 8.20.7
* M. Müger, *On the structure of modular categories*, Proc. London Math. Soc. **87** (2003),
  291–308, [arXiv:math/0201017](https://arxiv.org/abs/math/0201017), Corollaries 2.14 and 2.16 for
  the two criteria under the hypothesis `D ≠ 0`; Remark 2.17 there attributes the argument with the
  handle slide to A. Beliakova and C. Blanchet, *Modular categories of types B, C and D*, Comment.
  Math. Helv. **76** (2001), 467–500
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory Matrix

universe w v u

namespace TauCeti

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

/-- **The handle slide**: in a braided pivotal fusion category, let `E` be the endomorphism of `X`
that encircles `X` by all simple objects, weighted by their dimensions. Then a strand `U` can be
moved across `E`, which turns the braiding of `X` and `U` into the reverse braiding. -/
theorem sum_rightDim_smul_leftPartialTrace_whiskerRight_comp_braiding (X U : C) :
    (∑ S : SimpleClasses C, endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim S.repr)) •
        leftPartialTrace ((β_ S.repr X).hom ≫ (β_ X S.repr).hom)) ▷ U ≫ (β_ X U).hom =
      (β_ U X).inv ≫
        U ◁ ∑ S : SimpleClasses C, endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim S.repr)) •
          leftPartialTrace ((β_ S.repr X).hom ≫ (β_ X S.repr).hom) := by
  -- The endomorphism is the average of `𝟙 X` between the two lifts of `X` to the centre.
  let φ := Center.averageHom k ((Center.ofBraidedRev C).obj X) ((Center.ofBraided C).obj X) (𝟙 X)
  have hφ : φ.f = ∑ S : SimpleClasses C, endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim S.repr)) •
      leftPartialTrace ((β_ S.repr X).hom ≫ (β_ X S.repr).hom) := by
    refine (Center.averageHom_f k _).trans (Finset.sum_congr rfl fun S _ ↦ ?_)
    rw [Center.encircle_def, Center.ofBraidedRev_obj_snd_β, Iso.symm_inv]
    exact congrArg (fun g ↦ _ • leftPartialTrace ((β_ S.repr X).hom ≫ g))
      ((congrArg (· ≫ (β_ X S.repr).hom) (id_whiskerRight X S.repr)).trans (Category.id_comp _))
  rw [← hφ]
  exact φ.comm U

section Spherical

variable {k} [SphericalCategory C]

/-- **A simple object with nonzero coefficient in `S *ᵥ d` is transparent**, for a braided spherical
fusion category with S-matrix `S` and dimensions `d`. -/
theorem transparentCenter_repr_of_sMatrix_mulVec_simpleDim_ne_zero {b : SimpleClasses C}
    (hb : (sMatrix k C *ᵥ simpleDim k C) b ≠ 0) : transparentCenter C b.repr := by
  set E := ∑ S : SimpleClasses C, endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim S.repr)) •
    leftPartialTrace ((β_ S.repr b.repr).hom ≫ (β_ b.repr S.repr).hom) with hE
  -- The trace of `E` is the coefficient of `S *ᵥ d` at `b`, so `E` is a nonzero scalar.
  have htr : leftTrace E = (sMatrix k C *ᵥ simpleDim k C) b • 𝟙 (𝟙_ C) := by
    simp only [hE, leftTrace_sum, leftTrace_smul, leftTrace_leftPartialTrace, Matrix.mulVec,
      dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← leftDim_eq_rightDim, ← simpleDim_def, mul_comm, mul_smul, sMatrix_comm, sMatrix_apply,
      endAlgEquivOfSimple_smul_id]
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k E
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [← hc, zero_smul, leftTrace_zero] at htr
    exact hb ((smul_eq_zero_iff_left (id_ne_zero (𝟙_ C))).1 htr.symm)
  refine transparentCenter_iff.2 fun U ↦ ?_
  have h := sum_rightDim_smul_leftPartialTrace_whiskerRight_comp_braiding k b.repr U
  rw [← hE, ← hc] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id] at h
  rw [smul_right_injective _ hc0 h, Iso.inv_hom_id]

/-- **Transparency read off the S-matrix**: in a braided spherical fusion category of nonzero global
dimension, a simple class `b` is transparent if and only if `S_bj = d_b * d_j` for every simple
class `j`. -/
theorem transparentCenter_repr_iff_forall_sMatrix_eq (hD : globalDim C ≠ 0) {b : SimpleClasses C} :
    transparentCenter C b.repr ↔
      ∀ j, sMatrix k C b j = simpleDim k C b * simpleDim k C j := by
  refine ⟨fun h j ↦ (Iso.refl _).sMatrix_eq_simpleDim_mul_simpleDim_of_iso (Iso.refl _)
    (transparentCenter_iff.1 h j.repr), fun h ↦
      transparentCenter_repr_of_sMatrix_mulVec_simpleDim_ne_zero (k := k) ?_⟩
  have hw : (sMatrix k C *ᵥ simpleDim k C) b =
      simpleDim k C b * endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) := by
    rw [endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [h j, sq, mul_assoc]
  rw [hw]
  exact mul_ne_zero (simpleDim_ne_zero b)
    ((endAlgEquivOfSimple k (𝟙_ C)).map_ne_zero_iff.2 fun h ↦ hD (congrArg End.asHom h))

variable (k C) [DecidableEq (SimpleClasses C)]

/-- **Nondegeneracy criterion**: the S-matrix of a braided spherical fusion category is invertible
if and only if the global dimension is nonzero and every transparent simple object is isomorphic to
the tensor unit. -/
theorem isUnit_sMatrix_iff_globalDim_ne_zero_and_forall_transparent :
    IsUnit (sMatrix k C) ↔
      globalDim C ≠ 0 ∧ ∀ (X : C) [Simple X], transparentCenter C X → Nonempty (X ≅ 𝟙_ C) := by
  refine ⟨fun hS ↦ ⟨fun h ↦ hS.globalDim_ne_zero_of_sMatrix ?_, fun X _ hX ↦
    hS.nonempty_iso_tensorUnit_of_sMatrix fun Y _ ↦ transparentCenter_iff.1 hX Y⟩,
    fun ⟨hD, h⟩ ↦ ?_⟩
  · rw [h]
    exact map_zero _
  have hw := sMatrix_mulVec_simpleDim_eq_single (k := k) (C := C) fun b hb ↦ by
    by_contra h0
    refine hb ?_
    rw [← b.classOf_repr, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact h _ (transparentCenter_repr_of_sMatrix_mulVec_simpleDim_ne_zero h0)
  refine (isUnit_pow_iff two_ne_zero).1 ?_
  rw [sMatrix_sq_of_sMatrix_mulVec_simpleDim hw]
  exact isUnit_dualMatrix.smul (Units.mk0 _
    ((endAlgEquivOfSimple k (𝟙_ C)).map_ne_zero_iff.2 fun h ↦ hD (congrArg End.asHom h)))

/-- **A braided spherical fusion category over an algebraically closed field of characteristic zero
is modular if and only if the tensor unit is its only transparent simple object**. Modular means
that the S-matrix is invertible. -/
theorem isUnit_sMatrix_iff_forall_transparent [CharZero k] :
    IsUnit (sMatrix k C) ↔
      ∀ (X : C) [Simple X], transparentCenter C X → Nonempty (X ≅ 𝟙_ C) := by
  rw [isUnit_sMatrix_iff_globalDim_ne_zero_and_forall_transparent]
  exact and_iff_right (globalDim_ne_zero k C)

end Spherical

end TauCeti
