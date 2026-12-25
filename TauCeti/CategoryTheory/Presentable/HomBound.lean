/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Uniformization
public import Mathlib.CategoryTheory.HomCongr

/-!
# Non-strict bounds on hom cardinals

Accessible set-valued functors have explicit non-strict growth bounds on presentable objects.
Applied to a uniformized small strong generator and induction on bounded colimit presentations,
this gives a numerical bound on hom cardinals in locally presentable categories.
-/

public section

open CategoryTheory Limits

universe w u

namespace CategoryTheory

/-- The successor of `μ ^ κ` is regular when `κ` and `μ` are regular. -/
lemma isRegular_succ_power {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular] :
    (Order.succ (μ ^ κ)).IsRegular := by
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ :=
    Cardinal.one_le_aleph0.trans (Fact.out : κ.IsRegular).aleph0_le
  exact Cardinal.isRegular_succ
    ((Fact.out : μ.IsRegular).aleph0_le.trans (Cardinal.self_le_power μ hκ₁))

/-- The successor of `μ ^ κ` is sharply greater than `κ` when `κ < μ` are regular. -/
lemma sharplyLT_succ_power {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    (hκμ : κ < μ) :
    let _ : Fact (Order.succ (μ ^ κ)).IsRegular := ⟨isRegular_succ_power⟩
    Cardinal.SharplyLT κ (Order.succ (μ ^ κ)) := by
  have hκ₀ := (Fact.out : κ.IsRegular).aleph0_le
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ := Cardinal.one_le_aleph0.trans hκ₀
  have hμκ : μ ≤ μ ^ κ := Cardinal.self_le_power μ hκ₁
  let _ : Fact (Order.succ (μ ^ κ)).IsRegular := ⟨isRegular_succ_power⟩
  apply Cardinal.SharplyLT.of_pow_lt (hκμ.trans_le hμκ |>.trans (Order.lt_succ _))
  intro α β hα hβ
  rw [Order.lt_succ_iff] at hβ ⊢
  calc
    β ^ α ≤ (μ ^ κ) ^ α := Cardinal.power_le_power_right hβ
    _ = μ ^ (κ * α) := by rw [Cardinal.power_mul]
    _ ≤ μ ^ κ := Cardinal.power_le_power_left (Fact.out : μ.IsRegular).ne_zero
      (Cardinal.mul_le_of_le hκ₀ le_rfl hα.le)

/-- An accessible set-valued functor grows at most from `μ` to `μ ^ κ` on
`μ`-presentable objects, once it preserves `κ`-presentable objects. -/
lemma mk_obj_le_power_of_isCardinalPresentable
    {C : Type u} [Category.{w} C] (F : C ⥤ Type w)
    {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory (Type w) κ]
    [F.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    (Y : C) [IsCardinalPresentable Y μ] (hκμ : κ < μ) :
    Cardinal.mk (F.obj Y) ≤ μ ^ κ := by
  let θ := Order.succ (μ ^ κ)
  let _ : Fact θ.IsRegular := ⟨by
    dsimp [θ]
    exact isRegular_succ_power⟩
  have hκθ : Cardinal.SharplyLT κ θ := sharplyLT_succ_power hκμ
  let _ : IsCardinalAccessibleCategory C θ := hκθ.isCardinalAccessibleCategory C
  let _ : IsCardinalAccessibleCategory (Type w) θ := hκθ.isCardinalAccessibleCategory _
  let _ : F.IsCardinalAccessible θ := Functor.isCardinalAccessible_of_le F hκθ.le
  have hF : F.PreservesCardinalPresentable θ :=
    IsCardinalAccessibleCategory.uniformization_aux F hκθ (fun X hX ↦
      isCardinalPresentable_monotone _ hκθ.le _
        (Functor.le_inverseImage_isCardinalPresentable F κ X hX))
  let _ := hF
  have hκ₁ : (1 : Cardinal.{w}) ≤ κ :=
    Cardinal.one_le_aleph0.trans (Fact.out : κ.IsRegular).aleph0_le
  let _ : IsCardinalPresentable Y θ := isCardinalPresentable_of_le Y
    ((Cardinal.self_le_power μ hκ₁).trans (Order.le_succ _))
  have hY : HasCardinalLT (F.obj Y) θ :=
    (Types.isCardinalPresentable_iff θ).1 (inferInstance : IsCardinalPresentable (F.obj Y) θ)
  exact Order.lt_succ_iff.1 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hY)

/-- Maps out of an object in the bounded colimit closure of `P` satisfy the
expected non-strict bound when all maps out of `P`-objects do. -/
lemma mk_hom_le_power_of_mem_colimitsCardinalClosure
    {C : Type u} [Category.{w} C] {P : ObjectProperty C} {κ lam μ : Cardinal.{w}}
    [Fact lam.IsRegular] [Fact μ.IsRegular]
    (Z : C) (hκlam : κ ≤ lam) (hP : ∀ (X : C), P X → Cardinal.mk (X ⟶ Z) ≤ μ ^ κ)
    {X : C} (hX : P.colimitsCardinalClosure lam X) : Cardinal.mk (X ⟶ Z) ≤ μ ^ lam := by
  induction hX with
  | of_mem X hX =>
      exact (hP X hX).trans (Cardinal.power_le_power_left
        (Fact.out : μ.IsRegular).ne_zero hκlam)
  | of_isoClosure e hX ih =>
      rw [← Cardinal.mk_congr (e.homCongr (Iso.refl Z))]
      exact ih
  | of_colimitPresentation pres _h ih =>
      let f : (_ ⟶ Z) → (∀ j, pres.diag.obj j ⟶ Z) := fun g j ↦ pres.ι.app j ≫ g
      have hf : Function.Injective f := by
        intro g g' hgg'
        exact pres.isColimit.hom_ext (fun j ↦ congrFun hgg' j)
      refine (Cardinal.mk_le_of_injective hf).trans ?_
      rw [Cardinal.mk_pi]
      rename_i a
      have hJ : HasCardinalLT (SmallCategoryCardinalLT.categoryFamily lam a) lam :=
        hasCardinalLT_of_hasCardinalLT_arrow (SmallCategoryCardinalLT.hasCardinalLT lam a)
      calc
        Cardinal.prod (fun j ↦ Cardinal.mk (pres.diag.obj j ⟶ Z)) ≤
            Cardinal.prod (fun _ ↦ μ ^ lam) := Cardinal.prod_le_prod _ _ ih
        _ = (μ ^ lam) ^ Cardinal.mk _ := Cardinal.prod_const' _ _
        _ ≤ (μ ^ lam) ^ lam := Cardinal.power_le_power_left
          (Cardinal.power_ne_zero _ (Fact.out : μ.IsRegular).ne_zero)
          ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ).le
        _ = μ ^ (lam * lam) := by rw [Cardinal.power_mul]
        _ = μ ^ lam := by rw [Cardinal.mul_eq_self (Fact.out : lam.IsRegular).aleph0_le]

/-- A small family of presentable objects can be used at one regular cardinal at
which all their lifted coyoneda functors are accessible and preserve presentables. -/
lemma exists_regular_uliftCoyoneda_uniformization
    {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C]
    (P : ObjectProperty C) [ObjectProperty.Small.{w} P]
    {κ₀ : Cardinal.{w}} [Fact κ₀.IsRegular] [IsCardinalLocallyPresentable C κ₀]
    (hP : P ≤ isCardinalPresentable C κ₀) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable C κ ∧ κ₀ ≤ κ ∧ ∀ A : Subtype P,
        (uliftCoyoneda.{w}.obj (Opposite.op A.val)).IsCardinalAccessible κ ∧
        (uliftCoyoneda.{w}.obj (Opposite.op A.val)).PreservesCardinalPresentable κ := by
  let F : Subtype P → C ⥤ Type w := fun A ↦ uliftCoyoneda.{w}.obj (Opposite.op A.val)
  let _ (A : Subtype P) : IsCardinalPresentable A.val κ₀ := hP _ A.property
  let _ (A : Subtype P) : (F A).IsCardinalAccessible κ₀ := by
    dsimp [F]
    infer_instance
  let _ (A : Subtype P) : (F A).IsAccessible.{w} :=
    (F A).isAccessible_of_isCardinalAccessible κ₀
  obtain ⟨κ₁, _, hC₁, hT₁, hF₁, hF₁'⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small F
  let _ : IsCardinalAccessibleCategory C κ₁ := hC₁
  let _ : IsCardinalAccessibleCategory (Type w) κ₁ := hT₁
  let _ (A : Subtype P) : (F A).IsCardinalAccessible κ₁ := hF₁ A
  let _ (A : Subtype P) : (F A).PreservesCardinalPresentable κ₁ := hF₁' A
  let ν := max κ₀ κ₁
  let θ := Order.succ ((2 : Cardinal.{w}) ^ ν)
  have hν₀ : Cardinal.aleph0 ≤ ν :=
    (Fact.out : κ₀.IsRegular).aleph0_le.trans (le_max_left _ _)
  let _ : Fact θ.IsRegular :=
    ⟨Cardinal.isRegular_succ (hν₀.trans (Cardinal.cantor _).le)⟩
  have h₀θ : Cardinal.SharplyLT κ₀ θ :=
    Cardinal.SharplyLT.succ_two_pow_of_le (le_max_left _ _) hν₀
  have h₁θ : Cardinal.SharplyLT κ₁ θ :=
    Cardinal.SharplyLT.succ_two_pow_of_le (le_max_right _ _) hν₀
  let _ : IsCardinalLocallyPresentable C θ := IsCardinalLocallyPresentable.of_le C h₀θ.le
  refine ⟨θ, inferInstance, inferInstance, h₀θ.le, fun A ↦ ⟨?_, ?_⟩⟩
  · exact Functor.isCardinalAccessible_of_le (F A) h₁θ.le
  · apply IsCardinalAccessibleCategory.uniformization_aux (F A) h₁θ
    intro X hX
    exact isCardinalPresentable_monotone _ h₁θ.le _
      (Functor.le_inverseImage_isCardinalPresentable (F A) κ₁ X hX)

/-- The non-strict hom bound at a regular cardinal which uniformizes a small
strong generator. -/
lemma mk_hom_le_of_uniformized
    {C : Type u} [Category.{w} C] (P : ObjectProperty C) [ObjectProperty.Small.{w} P]
    {κ lam μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact lam.IsRegular] [Fact μ.IsRegular]
    [IsCardinalLocallyPresentable C κ] (hPs : P.IsStrongGenerator)
    (hPκ : P ≤ isCardinalPresentable C κ)
    (hF : ∀ A : Subtype P,
      (uliftCoyoneda.{w}.obj (Opposite.op A.val)).IsCardinalAccessible κ ∧
      (uliftCoyoneda.{w}.obj (Opposite.op A.val)).PreservesCardinalPresentable κ)
    (hκlam : κ < lam) (hκμ : κ < μ) (X Y : C)
    [IsCardinalPresentable X lam] [IsCardinalPresentable Y μ] :
    Cardinal.mk (X ⟶ Y) ≤ μ ^ lam := by
  let _ (A : Subtype P) : (uliftCoyoneda.{w}.obj (Opposite.op A.val)).IsCardinalAccessible κ :=
    (hF A).1
  let _ (A : Subtype P) :
      (uliftCoyoneda.{w}.obj (Opposite.op A.val)).PreservesCardinalPresentable κ := (hF A).2
  have hgen (A : C) (hA : P A) : Cardinal.mk (A ⟶ Y) ≤ μ ^ κ := by
    have h := mk_obj_le_power_of_isCardinalPresentable
      (uliftCoyoneda.{w}.obj (Opposite.op (⟨A, hA⟩ : Subtype P).val)) Y hκμ
    exact (Cardinal.mk_congr (Equiv.ulift : ULift.{w} (A ⟶ Y) ≃ (A ⟶ Y)).symm).le.trans h
  have hPlam : P ≤ isCardinalPresentable C lam :=
    hPκ.trans (isCardinalPresentable_monotone C hκlam.le)
  have hclosure : isCardinalPresentable C lam = P.colimitsCardinalClosure lam :=
    IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hPs hPlam
  apply mk_hom_le_power_of_mem_colimitsCardinalClosure Y hκlam.le hgen
  rw [← hclosure]
  infer_instance

/-- Every locally presentable category has a regular threshold above which
presentability gives the non-strict hom-cardinality estimate `|Hom(X, Y)| ≤ μ ^ lam`.

This is the numerical estimate used to count lifting squares; it is not a strict
`HasCardinalLT` assertion. -/
theorem exists_regular_hom_cardinal_le
    {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalLocallyPresentable C κ ∧
      ∀ (lam μ : Cardinal.{w}) [Fact lam.IsRegular] [Fact μ.IsRegular],
        κ < lam → κ < μ → ∀ (X Y : C)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y μ],
          Cardinal.mk (X ⟶ Y) ≤ μ ^ lam := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ₀
  obtain ⟨κ, _, hCκ, h₀κ, hF⟩ :=
    exists_regular_uliftCoyoneda_uniformization P hP.le_isCardinalPresentable
  let _ : IsCardinalLocallyPresentable C κ := hCκ
  refine ⟨κ, inferInstance, hCκ, ?_⟩
  intro lam μ _ _ hκlam hκμ X Y _ _
  exact mk_hom_le_of_uniformized P hP.isStrongGenerator
    (hP.le_isCardinalPresentable.trans (isCardinalPresentable_monotone C h₀κ))
    hF hκlam hκμ X Y

/-- A chosen regular threshold for the non-strict hom-cardinality estimate.
Use `homBoundCardinal_spec` rather than the implementation of this choice. -/
noncomputable def homBoundCardinal (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C] :
    Cardinal.{w} := (exists_regular_hom_cardinal_le (C := C)).choose

/-- The chosen hom-bound threshold is regular. -/
lemma fact_homBoundCardinal (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C] :
    Fact (homBoundCardinal C).IsRegular :=
  (exists_regular_hom_cardinal_le (C := C)).choose_spec.choose

/-- The local-presentability and non-strict hom-bound specifications of the chosen threshold. -/
lemma homBoundCardinal_spec (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C] :
    let _ : Fact (homBoundCardinal C).IsRegular := fact_homBoundCardinal C
    IsCardinalLocallyPresentable C (homBoundCardinal C) ∧
      ∀ (lam μ : Cardinal.{w}) [Fact lam.IsRegular] [Fact μ.IsRegular],
        homBoundCardinal C < lam → homBoundCardinal C < μ → ∀ (X Y : C)
          [IsCardinalPresentable X lam] [IsCardinalPresentable Y μ],
          Cardinal.mk (X ⟶ Y) ≤ μ ^ lam := by
  let _ : Fact (homBoundCardinal C).IsRegular := fact_homBoundCardinal C
  exact (exists_regular_hom_cardinal_le (C := C)).choose_spec.choose_spec

end CategoryTheory
