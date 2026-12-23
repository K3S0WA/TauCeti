/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
public import TauCeti.AlgebraicTopology.ModelCategory.TwoVariable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Left Quillen bifunctors

A left Quillen bifunctor preserves initial objects in each variable and sends pushout-products of
cofibrations to cofibrations, and to trivial cofibrations when either input is a trivial
cofibration. No adjunction-of-two-variables hypothesis is required.

Fixing a cofibrant object in either variable gives a left Quillen functor. The proof uses the weak
factorization systems directly: lifts for an initial-corner pushout-product restrict to lifts for
the fixed-variable map. This avoids identifying the pushout with a chosen model of its source.
Consequently, the bifunctor satisfies Brown's hypothesis in each variable, so the product of the
cofibrant derivability structures derives it and it has a left derived bifunctor.

The initial-object fields use `Nonempty` because `IsInitial` contains data while
`IsLeftQuillenBifunctor` is a proposition. The public elimination lemmas return `IsInitial`.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] [ModelCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [ModelCategory C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [ModelCategory C₃]

/-- A bifunctor between model categories is left Quillen when it preserves initial objects in each
variable and satisfies the three pushout-product conditions on cofibrations. -/
class IsLeftQuillenBifunctor (F : C₁ ⥤ C₂ ⥤ C₃) : Prop where
  nonempty_isInitial_obj_left {I : C₁} (hI : IsInitial I) (Y : C₂) :
    Nonempty (IsInitial ((F.obj I).obj Y))
  nonempty_isInitial_obj_right (X : C₁) {I : C₂} (hI : IsInitial I) :
    Nonempty (IsInitial ((F.obj X).obj I))
  cofibrations_pushoutObjObjι {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂) :
    cofibrations C₁ f₁ → cofibrations C₂ f₂ → cofibrations C₃ sq.ι
  trivialCofibrations_pushoutObjObjι_left {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂) :
    trivialCofibrations C₁ f₁ → cofibrations C₂ f₂ → trivialCofibrations C₃ sq.ι
  trivialCofibrations_pushoutObjObjι_right {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂) :
    cofibrations C₁ f₁ → trivialCofibrations C₂ f₂ → trivialCofibrations C₃ sq.ι

namespace IsLeftQuillenBifunctor

variable {F : C₁ ⥤ C₂ ⥤ C₃} [IsLeftQuillenBifunctor F]

/-- The image of an initial object in the first variable is initial. -/
noncomputable def isInitial_obj_left {I : C₁} (hI : IsInitial I) (Y : C₂) :
    IsInitial ((F.obj I).obj Y) :=
  (IsLeftQuillenBifunctor.nonempty_isInitial_obj_left hI Y).some

/-- The image of an initial object in the second variable is initial. -/
noncomputable def isInitial_obj_right (X : C₁) {I : C₂} (hI : IsInitial I) :
    IsInitial ((F.obj X).obj I) :=
  (IsLeftQuillenBifunctor.nonempty_isInitial_obj_right X hI).some

/-- A left Quillen bifunctor sends the pushout-product of two cofibrations to a cofibration. -/
instance cofibration_pushoutObjObjι {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂)
    [Cofibration f₁] [Cofibration f₂] : Cofibration sq.ι := by
  rw [cofibration_iff]
  exact IsLeftQuillenBifunctor.cofibrations_pushoutObjObjι _ _ sq
    (mem_cofibrations _) (mem_cofibrations _)

/-- If the first input is a trivial cofibration, its pushout-product with a cofibration is a weak
equivalence. -/
instance weakEquivalence_pushoutObjObjι_left {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂)
    [Cofibration f₁] [WeakEquivalence f₁] [Cofibration f₂] : WeakEquivalence sq.ι := by
  rw [weakEquivalence_iff]
  exact (IsLeftQuillenBifunctor.trivialCofibrations_pushoutObjObjι_left _ _ sq
    (mem_trivialCofibrations _) (mem_cofibrations _)).2

/-- If the second input is a trivial cofibration, its pushout-product with a cofibration is a weak
equivalence. -/
instance weakEquivalence_pushoutObjObjι_right {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂)
    [Cofibration f₁] [Cofibration f₂] [WeakEquivalence f₂] : WeakEquivalence sq.ι := by
  rw [weakEquivalence_iff]
  exact (IsLeftQuillenBifunctor.trivialCofibrations_pushoutObjObjι_right _ _ sq
    (mem_cofibrations _) (mem_trivialCofibrations _)).2

omit [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃]
  [IsLeftQuillenBifunctor F] in
private lemma hasLiftingProperty_map_right_of_isInitial_left
    {I X : C₁} (i : I ⟶ X) {K L : C₂} (j : K ⟶ L)
    (sq : F.PushoutObjObj i j) (hIK : IsInitial ((F.obj I).obj K))
    (hIL : IsInitial ((F.obj I).obj L)) {A B : C₃} (p : A ⟶ B)
    (h : HasLiftingProperty sq.ι p) : HasLiftingProperty ((F.obj X).map j) p := by
  let _ := h
  constructor
  intro a b s
  let t : sq.pt ⟶ A := sq.isPushout.desc a (hIL.to A) (hIK.hom_ext _ _)
  have ht : t ≫ p = sq.ι ≫ b := by
    apply sq.hom_ext
    · simpa only [t, IsPushout.inl_desc_assoc, sq.inl_ι_assoc] using s.w
    · exact hIL.hom_ext _ _
  let s' : CommSq t sq.ι p b := ⟨ht⟩
  exact CommSq.HasLift.mk'
    { l := s'.lift
      fac_left := by
        rw [← sq.inl_ι, Category.assoc, s'.fac_left]
        exact IsPushout.inl_desc _ _ _ _
      fac_right := s'.fac_right }

omit [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃]
  [IsLeftQuillenBifunctor F] in
private lemma hasLiftingProperty_map_left_of_isInitial_right
    {K L : C₁} (j : K ⟶ L) {I Y : C₂} (i : I ⟶ Y)
    (sq : F.PushoutObjObj j i) (hKI : IsInitial ((F.obj K).obj I))
    (hLI : IsInitial ((F.obj L).obj I)) {A B : C₃} (p : A ⟶ B)
    (h : HasLiftingProperty sq.ι p) : HasLiftingProperty ((F.map j).app Y) p :=
  hasLiftingProperty_map_right_of_isInitial_left (F := F.flip) i j sq.flip hKI hLI p h

/-- Fixing a cofibrant first variable preserves cofibrations in the second variable. -/
lemma cofibration_map_right (X : C₁) (hX : IsCofibrant X)
    {K L : C₂} (j : K ⟶ L) (hj : cofibrations C₂ j) :
    cofibrations C₃ ((F.obj X).map j) := by
  let _ : IsCofibrant X := hX
  rw [← llp_eq_of_wfs (cofibrations C₃) (trivialFibrations C₃)]
  intro A B p hp
  let sq := Functor.PushoutObjObj.ofHasPushout F (initial.to X) j
  exact hasLiftingProperty_map_right_of_isInitial_left (initial.to X) j sq
    (isInitial_obj_left initialIsInitial K) (isInitial_obj_left initialIsInitial L) p
    (hasLiftingProperty_of_wfs sq.ι p
      (IsLeftQuillenBifunctor.cofibrations_pushoutObjObjι _ _ sq (mem_cofibrations _) hj) hp)

/-- Fixing a cofibrant first variable preserves trivial cofibrations in the second variable. -/
lemma trivialCofibration_map_right (X : C₁) (hX : IsCofibrant X)
    {K L : C₂} (j : K ⟶ L) (hj : trivialCofibrations C₂ j) :
    trivialCofibrations C₃ ((F.obj X).map j) := by
  let _ : IsCofibrant X := hX
  rw [← llp_eq_of_wfs (trivialCofibrations C₃) (fibrations C₃)]
  intro A B p hp
  let sq := Functor.PushoutObjObj.ofHasPushout F (initial.to X) j
  exact hasLiftingProperty_map_right_of_isInitial_left (initial.to X) j sq
    (isInitial_obj_left initialIsInitial K) (isInitial_obj_left initialIsInitial L) p
    (hasLiftingProperty_of_wfs sq.ι p
      (IsLeftQuillenBifunctor.trivialCofibrations_pushoutObjObjι_right _ _ sq
        (mem_cofibrations _) hj) hp)

/-- Fixing a cofibrant first variable gives a left Quillen functor in the second variable. -/
instance isLeftQuillen_obj (X : C₁) [hX : IsCofibrant X] : IsLeftQuillen (F.obj X) := by
  apply IsLeftQuillen.of
  · intro K L j hj
    exact cofibration_map_right (F := F) X hX j hj
  · intro K L j hj
    exact trivialCofibration_map_right (F := F) X hX j hj

/-- Fixing a cofibrant second variable preserves cofibrations in the first variable. -/
lemma cofibration_map_left (Y : C₂) (hY : IsCofibrant Y)
    {K L : C₁} (j : K ⟶ L) (hj : cofibrations C₁ j) :
    cofibrations C₃ ((F.map j).app Y) := by
  let _ : IsCofibrant Y := hY
  rw [← llp_eq_of_wfs (cofibrations C₃) (trivialFibrations C₃)]
  intro A B p hp
  let sq := Functor.PushoutObjObj.ofHasPushout F j (initial.to Y)
  exact hasLiftingProperty_map_left_of_isInitial_right j (initial.to Y) sq
    (isInitial_obj_right K initialIsInitial) (isInitial_obj_right L initialIsInitial) p
    (hasLiftingProperty_of_wfs sq.ι p
      (IsLeftQuillenBifunctor.cofibrations_pushoutObjObjι _ _ sq hj (mem_cofibrations _)) hp)

/-- Fixing a cofibrant second variable preserves trivial cofibrations in the first variable. -/
lemma trivialCofibration_map_left (Y : C₂) (hY : IsCofibrant Y)
    {K L : C₁} (j : K ⟶ L) (hj : trivialCofibrations C₁ j) :
    trivialCofibrations C₃ ((F.map j).app Y) := by
  let _ : IsCofibrant Y := hY
  rw [← llp_eq_of_wfs (trivialCofibrations C₃) (fibrations C₃)]
  intro A B p hp
  let sq := Functor.PushoutObjObj.ofHasPushout F j (initial.to Y)
  exact hasLiftingProperty_map_left_of_isInitial_right j (initial.to Y) sq
    (isInitial_obj_right K initialIsInitial) (isInitial_obj_right L initialIsInitial) p
    (hasLiftingProperty_of_wfs sq.ι p
      (IsLeftQuillenBifunctor.trivialCofibrations_pushoutObjObjι_left _ _ sq hj
        (mem_cofibrations _)) hp)

/-- Fixing a cofibrant second variable gives a left Quillen functor in the first variable. -/
instance isLeftQuillen_flip_obj (Y : C₂) [hY : IsCofibrant Y] :
    IsLeftQuillen (F.flip.obj Y) := by
  apply IsLeftQuillen.of
  · intro K L j hj
    exact cofibration_map_left (F := F) Y hY j hj
  · intro K L j hj
    exact trivialCofibration_map_left (F := F) Y hY j hj

/-- A left Quillen bifunctor satisfies Brown's hypothesis with the first variable fixed. -/
lemma weakEquivalences_map_right (X : C₁) (hX : IsCofibrant X) :
    ∀ ⦃K L : C₂⦄ (j : K ⟶ L), IsCofibrant K → IsCofibrant L →
      Cofibration j → WeakEquivalence j → weakEquivalences C₃ ((F.obj X).map j) := by
  intro K L j _ _ hj hw
  exact (trivialCofibration_map_right X hX j ⟨hj.mem, hw.mem⟩).2

/-- A left Quillen bifunctor satisfies Brown's hypothesis with the second variable fixed. -/
lemma weakEquivalences_map_left (Y : C₂) (hY : IsCofibrant Y) :
    ∀ ⦃K L : C₁⦄ (j : K ⟶ L), IsCofibrant K → IsCofibrant L →
      Cofibration j → WeakEquivalence j → weakEquivalences C₃ ((F.flip.obj Y).map j) := by
  intro K L j _ _ hj hw
  exact (trivialCofibration_map_left Y hY j ⟨hj.mem, hw.mem⟩).2

end IsLeftQuillenBifunctor

variable (F : C₁ ⥤ C₂ ⥤ C₃) [IsLeftQuillenBifunctor F]
  {H : Type u₄} [Category.{v₄} H] (L_E : C₃ ⥤ H)
  [L_E.IsLocalization (weakEquivalences C₃)]

/-- The product cofibrant localizer derives a left Quillen bifunctor followed by localization. -/
theorem derives_uncurry_comp_of_isLeftQuillenBifunctor :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives (Functor.uncurry.obj F ⋙ L_E) :=
  CofibrantObject.prod_localizerMorphism_derives_uncurry_comp F (weakEquivalences C₃) L_E
    (fun X hX ↦ IsLeftQuillenBifunctor.weakEquivalences_map_right X hX)
    (fun Y hY ↦ IsLeftQuillenBifunctor.weakEquivalences_map_left Y hY)

/-- The product cofibrant localizer derives a postcomposed left Quillen bifunctor. -/
theorem derives_uncurry_postcompose_of_isLeftQuillenBifunctor :
    ((CofibrantObject.localizerMorphism C₁).prod
      (CofibrantObject.localizerMorphism C₂)).Derives
        (Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L_E)) :=
  CofibrantObject.prod_localizerMorphism_derives_uncurry_postcompose F
    (weakEquivalences C₃) L_E
    (fun X hX ↦ IsLeftQuillenBifunctor.weakEquivalences_map_right X hX)
    (fun Y hY ↦ IsLeftQuillenBifunctor.weakEquivalences_map_left Y hY)

/-- A localized left Quillen bifunctor has a left derived bifunctor. -/
theorem hasLeftDerivedFunctor₂_of_isLeftQuillenBifunctor :
    (F ⋙ (Functor.whiskeringRight C₂ C₃ H).obj L_E).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
  hasLeftDerivedFunctor₂_of_cofibrant F (weakEquivalences C₃) L_E
    (fun X hX ↦ IsLeftQuillenBifunctor.weakEquivalences_map_right X hX)
    (fun Y hY ↦ IsLeftQuillenBifunctor.weakEquivalences_map_left Y hY)

end HomotopicalAlgebra
