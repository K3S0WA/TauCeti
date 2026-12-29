/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Quillen equivalences

A Quillen adjunction is a Quillen equivalence when its left adjoint induces an equivalence
from the localization of the cofibrant objects to the localization of the target. We identify
this induced functor with the total left derived functor and characterize Quillen equivalences
by the derived adjunction, by weak equivalences of adjuncts, and by the derived unit and counit.
-/

@[expose] public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

noncomputable section

/-- The morphism of localizers induced by the left adjoint of a Quillen adjunction, restricted
to the cofibrant objects of its source. -/
@[simps]
def cofibrantLocalizerMorphism (_adj : F ⊣ G) [IsLeftQuillen F] :
    LocalizerMorphism (weakEquivalences (CofibrantObject C)) (weakEquivalences D) where
  functor := CofibrantObject.ι ⋙ F
  map X Y f hf := by
    -- The full-subcategory inclusion maps `f` to its underlying morphism `f.hom`.
    change weakEquivalences D (F.map f.hom)
    have hf' : WeakEquivalence f.hom := (weakEquivalence_iff_of_objectProperty C f).1
      ((weakEquivalence_iff f).2 hf)
    let _ : WeakEquivalence f.hom := hf'
    apply map_mem_of_weakEquivalence_of_isCofibrant F (weakEquivalences D) ?_
    intro X Y g hX hY hcof hwe
    let _ : IsCofibrant X := hX
    let _ : IsCofibrant Y := hY
    let _ : Cofibration g := hcof
    let _ : WeakEquivalence g := hwe
    exact (IsLeftQuillen.map_weakEquivalence_of_cofibration F g).mem

/-- The restricted localizer is literally the composite of the cofibrant-object inclusion with
the left adjoint. -/
def cofibrantLocalizerMorphismComm (adj : F ⊣ G) [IsLeftQuillen F] :
    CofibrantObject.ι ⋙ F ≅ adj.cofibrantLocalizerMorphism.functor :=
  Iso.refl _

/-- A Quillen adjunction is a Quillen equivalence when its restricted left adjoint induces an
equivalence of localized categories. -/
def IsQuillenEquivalence (adj : F ⊣ G) [IsLeftQuillen F] : Prop :=
  adj.cofibrantLocalizerMorphism.IsLocalizedEquivalence

/-- Constructor for the Quillen-equivalence predicate from its defining localized equivalence. -/
lemma isQuillenEquivalence_of_isLocalizedEquivalence (adj : F ⊣ G) [IsLeftQuillen F]
    (h : adj.cofibrantLocalizerMorphism.IsLocalizedEquivalence) : adj.IsQuillenEquivalence := h

/-- Eliminator exposing the defining localized equivalence. -/
lemma IsQuillenEquivalence.isLocalizedEquivalence {adj : F ⊣ G} [IsLeftQuillen F]
    (h : adj.IsQuillenEquivalence) : adj.cofibrantLocalizerMorphism.IsLocalizedEquivalence := h

/-- The Quillen-equivalence predicate is definitionally its localized-equivalence formulation. -/
theorem isQuillenEquivalence_iff_isLocalizedEquivalence (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔ adj.cofibrantLocalizerMorphism.IsLocalizedEquivalence :=
  Iff.rfl

section DerivedCharacterizations

variable (adj : F ⊣ G) [IsLeftQuillen F]

variable {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- The localizer-induced functor is the total left derived functor, up to the canonical
localized cofibrant inclusion. The isomorphism is supplied by derived-functor uniqueness. -/
noncomputable def localizedFunctorIsoTotalLeftDerived :
    adj.cofibrantLocalizerMorphism.localizedFunctor
        (weakEquivalences (CofibrantObject C)).Q LD ≅
      (CofibrantObject.localizerMorphism C).localizedFunctor
        (weakEquivalences (CofibrantObject C)).Q LC ⋙ Quillen.totalLeftDerived LC LD F := by
  let Lcof := (weakEquivalences (CofibrantObject C)).Q
  let Φ := adj.cofibrantLocalizerMorphism
  let J := (CofibrantObject.localizerMorphism C).localizedFunctor Lcof LC
  let K := Φ.localizedFunctor Lcof LD
  let LF : HC ⥤ HD := Quillen.totalLeftDerived LC LD F
  let α : LC ⋙ LF ⟶ F ⋙ LD := Quillen.totalLeftDerivedCounit LC LD F
  let eK : Lcof ⋙ K ≅ Φ.functor ⋙ LD := (CatCommSq.iso Φ.functor Lcof LD K).symm
  have hα : IsIso (Functor.whiskerLeft CofibrantObject.ι α) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    exact (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD LF α).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F) X.obj X.property
  let _ : IsIso (Functor.whiskerLeft CofibrantObject.ι α) := hα
  let eJ : Lcof ⋙ (J ⋙ LF) ≅ Φ.functor ⋙ LD :=
    (Functor.associator Lcof J LF).symm ≪≫
      Functor.isoWhiskerRight (CatCommSq.iso
        (CofibrantObject.localizerMorphism C).functor Lcof LC J).symm LF ≪≫
      Functor.associator CofibrantObject.ι LC LF ≪≫
      asIso (Functor.whiskerLeft CofibrantObject.ι α) ≪≫
      (Functor.associator CofibrantObject.ι F LD).symm
  let _ : K.IsLeftDerivedFunctor eK.hom (weakEquivalences (CofibrantObject C)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ K eK
  let _ : (J ⋙ LF).IsLeftDerivedFunctor eJ.hom (weakEquivalences (CofibrantObject C)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ (J ⋙ LF) eJ
  -- The local definitions `J`, `K`, and `LF` are exactly the functors in the public statement.
  change K ≅ J ⋙ LF
  exact Functor.leftDerivedUnique (J ⋙ LF) K eK.hom eJ.hom
    (weakEquivalences (CofibrantObject C))

/-- The defining localized equivalence is equivalent to invertibility of the total left derived
functor. -/
theorem isQuillenEquivalence_iff_totalLeftDerived_isEquivalence :
    adj.IsQuillenEquivalence ↔ (Quillen.totalLeftDerived LC LD F).IsEquivalence := by
  let Lcof := (weakEquivalences (CofibrantObject C)).Q
  let Φ := adj.cofibrantLocalizerMorphism
  let J := (CofibrantObject.localizerMorphism C).localizedFunctor Lcof LC
  let K := Φ.localizedFunctor Lcof LD
  let LF : HC ⥤ HD := Quillen.totalLeftDerived LC LD F
  let e : K ≅ J ⋙ LF := adj.localizedFunctorIsoTotalLeftDerived LC LD
  constructor
  · intro h
    let _ : Φ.IsLocalizedEquivalence := h.isLocalizedEquivalence
    have hK : K.IsEquivalence := Φ.isEquivalence Lcof LD K
    let _ : K.IsEquivalence := hK
    have hJLF : (J ⋙ LF).IsEquivalence := Functor.isEquivalence_of_iso e
    let _ : (J ⋙ LF).IsEquivalence := hJLF
    exact Functor.isEquivalence_of_comp_left J LF
  · intro h
    let _ : LF.IsEquivalence := h
    have hJLF : (J ⋙ LF).IsEquivalence := inferInstance
    let _ : (J ⋙ LF).IsEquivalence := hJLF
    have hK : K.IsEquivalence := Functor.isEquivalence_of_iso e.symm
    let _ : K.IsEquivalence := hK
    exact isQuillenEquivalence_of_isLocalizedEquivalence adj
      (LocalizerMorphism.IsLocalizedEquivalence.mk' Φ Lcof LD K)

/-- A Quillen equivalence is exactly a Quillen adjunction whose two canonical total derived
functors are equivalences. -/
theorem isQuillenEquivalence_iff_derived_isEquivalence :
    adj.IsQuillenEquivalence ↔
      (Quillen.totalLeftDerived LC LD F).IsEquivalence ∧
        (Quillen.totalRightDerived LC LD adj).IsEquivalence := by
  rw [adj.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence LC LD]
  constructor
  · intro h
    let _ : (Quillen.totalLeftDerived LC LD F).IsEquivalence := h
    exact ⟨inferInstance, (Quillen.derived LC LD adj).isEquivalence_right_of_isEquivalence_left⟩
  · exact fun h ↦ h.1

/-- The canonical derived adjunction of a Quillen equivalence, upgraded to an adjoint
equivalence of categories. -/
noncomputable def derivedEquivalence (h : adj.IsQuillenEquivalence) : HC ≌ HD := by
  let _ : (Quillen.totalLeftDerived LC LD F).IsEquivalence :=
    (adj.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence LC LD).1 h
  exact (Quillen.derived LC LD adj).toEquivalence

/-- The forward functor of `derivedEquivalence` is the canonical total left derived functor. -/
theorem derivedEquivalence_functor (h : adj.IsQuillenEquivalence) :
    (adj.derivedEquivalence LC LD h).functor = Quillen.totalLeftDerived LC LD F :=
  rfl

/-- The inverse of `derivedEquivalence` is the canonical total right derived functor. -/
theorem derivedEquivalence_inverse (h : adj.IsQuillenEquivalence) :
    (adj.derivedEquivalence LC LD h).inverse = Quillen.totalRightDerived LC LD adj :=
  rfl

/-- If the derived unit is invertible at localized cofibrant objects and the derived counit at
localized fibrant objects, then the total left derived functor is an equivalence. -/
theorem isEquivalence_totalLeftDerived_of_derived_unit_counit
    (hu : ∀ X : C, IsCofibrant X →
      IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X)))
    (hc : ∀ Y : D, IsFibrant Y →
      IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y))) :
    (Quillen.totalLeftDerived LC LD F).IsEquivalence := by
  let _ : LC.EssSurj := Localization.essSurj LC (weakEquivalences C)
  let _ : LD.EssSurj := Localization.essSurj LD (weakEquivalences D)
  have hu' : ∀ A : HC, IsIso ((Quillen.derived LC LD adj).unit.app A) := by
    intro A
    let X := LC.objPreimage A
    let e : LC.obj (CofibrantObject.HoCat.resolutionObj X) ≅ A :=
      Localization.isoOfHom LC (weakEquivalences C)
        (CofibrantObject.HoCat.pResolutionObj X) (by
          rw [← weakEquivalence_iff]
          infer_instance) ≪≫ LC.objObjPreimageIso A
    exact (NatTrans.isIso_app_iff_of_iso (Quillen.derived LC LD adj).unit e).1
      (hu _ inferInstance)
  have hc' : ∀ B : HD, IsIso ((Quillen.derived LC LD adj).counit.app B) := by
    intro B
    let Y := LD.objPreimage B
    let e : LD.obj (FibrantObject.HoCat.resolutionObj Y) ≅ B :=
      (Localization.isoOfHom LD (weakEquivalences D)
        (FibrantObject.HoCat.iResolutionObj Y) (by
          rw [← weakEquivalence_iff]
          infer_instance)).symm ≪≫ LD.objObjPreimageIso B
    exact (NatTrans.isIso_app_iff_of_iso (Quillen.derived LC LD adj).counit e).1
      (hc _ inferInstance)
  let _ : ∀ A : HC, IsIso ((Quillen.derived LC LD adj).unit.app A) := hu'
  let _ : ∀ B : HD, IsIso ((Quillen.derived LC LD adj).counit.app B) := hc'
  exact (Quillen.derived LC LD adj).toEquivalence.isEquivalence_functor

/-- The replacement form of the derived-adjoint-equivalence characterization: the derived unit
is invertible on localized cofibrant objects and the derived counit on localized fibrant objects. -/
theorem isQuillenEquivalence_iff_derived_unit_counit :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X →
        IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X))) ∧
      (∀ Y : D, IsFibrant Y →
        IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y))) := by
  rw [adj.isQuillenEquivalence_iff_totalLeftDerived_isEquivalence LC LD]
  constructor
  · intro h
    let _ : (Quillen.totalLeftDerived LC LD F).IsEquivalence := h
    exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩
  · rintro ⟨hu, hc⟩
    exact adj.isEquivalence_totalLeftDerived_of_derived_unit_counit LC LD hu hc

/-- The unit followed by the right adjoint of a fibrant replacement of `F.obj X`. -/
noncomputable def fibrantReplacementUnit (X : C) :
    X ⟶ G.obj (FibrantObject.HoCat.resolutionObj (F.obj X)) :=
  adj.unit.app X ≫ G.map (FibrantObject.HoCat.iResolutionObj (F.obj X))

omit [ModelCategory C] [IsLeftQuillen F] in
/-- The replacement unit is the adjunct of the fibrant-replacement morphism. -/
theorem fibrantReplacementUnit_eq_homEquiv (X : C) :
    adj.fibrantReplacementUnit X = (adj.homEquiv X _)
      (FibrantObject.HoCat.iResolutionObj (F.obj X)) := by
  rw [Adjunction.homEquiv_apply]
  rfl

/-- The left adjoint of a cofibrant replacement of `G.obj Y`, followed by the counit. -/
noncomputable def cofibrantReplacementCounit (Y : D) :
    F.obj (CofibrantObject.HoCat.resolutionObj (G.obj Y)) ⟶ Y :=
  F.map (CofibrantObject.HoCat.pResolutionObj (G.obj Y)) ≫ adj.counit.app Y

omit [ModelCategory D] [IsLeftQuillen F] in
/-- The replacement counit is the inverse adjunct of the cofibrant-replacement morphism. -/
theorem cofibrantReplacementCounit_eq_homEquiv_symm (Y : D) :
    adj.cofibrantReplacementCounit Y = (adj.homEquiv _ Y).symm
      (CofibrantObject.HoCat.pResolutionObj (G.obj Y)) := by
  rw [Adjunction.homEquiv_symm_apply]
  rfl

omit [ModelCategory D] [IsLeftQuillen F] in
/-- Applying the original hom-equivalence to the replacement counit recovers the replacement. -/
@[simp]
theorem homEquiv_cofibrantReplacementCounit (Y : D) :
    (adj.homEquiv _ Y) (adj.cofibrantReplacementCounit Y) =
      CofibrantObject.HoCat.pResolutionObj (G.obj Y) := by
  rw [adj.cofibrantReplacementCounit_eq_homEquiv_symm]
  exact Equiv.apply_symm_apply _ _

/-- Compatibility of the derived hom-equivalence with the original one, using the canonical
left-derived counit and right-derived unit. -/
theorem derived_homEquiv_comp {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    (Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
        ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f) =
      LC.map ((adj.homEquiv X Y) f) ≫ (Quillen.totalRightDerivedUnit LC LD adj).app Y := by
  calc
    _ = (Quillen.derived LC LD adj).unit.app (LC.obj X) ≫
        (Quillen.totalRightDerived LC LD adj).map
          ((Quillen.totalLeftDerivedCounit LC LD F).app X) ≫
        (Quillen.totalRightDerived LC LD adj).map (LD.map f) := by
      rw [Adjunction.homEquiv_apply, Functor.map_comp]
    _ = (LC.map (adj.unit.app X) ≫
        (Quillen.totalRightDerivedUnit LC LD adj).app (F.obj X)) ≫
        (Quillen.totalRightDerived LC LD adj).map (LD.map f) := by
      rw [← Category.assoc, Quillen.derived_unit_comp]
    _ = LC.map (adj.unit.app X) ≫ LC.map (G.map f) ≫
        (Quillen.totalRightDerivedUnit LC LD adj).app Y := by
      have hβ := (Quillen.totalRightDerivedUnit LC LD adj).naturality f
      simp only [Functor.comp_map] at hβ
      simp only [Category.assoc, ← hβ]
    _ = _ := by
      rw [Adjunction.homEquiv_apply, Functor.map_comp]
      simp only [Category.assoc]

/-- A weak equivalence from a cofibrant object under the left adjoint has a weak-equivalence
adjunct when the derived unit is invertible at the source. -/
theorem weakEquivalence_homEquiv_of_weakEquivalence_of_derived_unit
    (hu : ∀ X : C, IsCofibrant X →
      IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X)))
    {X : C} (hX : IsCofibrant X) {Y : D} (hY : IsFibrant Y)
    (f : F.obj X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence ((adj.homEquiv X Y) f) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((Quillen.totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (Quillen.isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LD.map f) := (weakEquivalence_iff_isIso_map LD f).1 hf
  let _ : IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X)) := hu X hX
  have hd : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) := by
    rw [Adjunction.homEquiv_apply, Functor.map_comp]
    infer_instance
  rw [adj.derived_homEquiv_comp LC LD f] at hd
  let _ : IsIso (LC.map ((adj.homEquiv X Y) f) ≫
    (Quillen.totalRightDerivedUnit LC LD adj).app Y) := hd
  exact (weakEquivalence_iff_isIso_map LC _).2 (IsIso.of_isIso_comp_right
    (LC.map ((adj.homEquiv X Y) f)) ((Quillen.totalRightDerivedUnit LC LD adj).app Y))

/-- A map from a cofibrant object under the left adjoint is a weak equivalence if its adjunct is
one and the derived counit is invertible at the fibrant target. -/
theorem weakEquivalence_of_weakEquivalence_homEquiv_of_derived_counit
    (hc : ∀ Y : D, IsFibrant Y →
      IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y)))
    {X : C} (hX : IsCofibrant X) {Y : D} (hY : IsFibrant Y)
    (f : F.obj X ⟶ Y) (hf : WeakEquivalence ((adj.homEquiv X Y) f)) :
    WeakEquivalence f := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((Quillen.totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (Quillen.isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LC.map ((adj.homEquiv X Y) f)) :=
    (weakEquivalence_iff_isIso_map LC _).1 hf
  let _ : IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y)) := hc Y hY
  have hd : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) := by
    rw [adj.derived_homEquiv_comp LC LD f]
    infer_instance
  let _ : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
    ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) := hd
  have hm : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f) := by
    rw [← ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)).symm_apply_apply
        ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f),
      Adjunction.homEquiv_symm_apply]
    infer_instance
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map f) := hm
  exact (weakEquivalence_iff_isIso_map LD f).2 (IsIso.of_isIso_comp_left
    ((Quillen.totalLeftDerivedCounit LC LD F).app X) (LD.map f))

/-- Weakness of every fibrant-replacement unit makes the derived unit invertible at each
localized cofibrant object. -/
theorem isIso_derived_unit_of_fibrantReplacementUnit
    (hu : ∀ X : C, IsCofibrant X → WeakEquivalence (adj.fibrantReplacementUnit X))
    {X : C} (hX : IsCofibrant X) :
    IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X)) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let r := FibrantObject.HoCat.iResolutionObj (F.obj X)
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((Quillen.totalRightDerivedUnit LC LD adj).app
      (FibrantObject.HoCat.resolutionObj (F.obj X))) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (Quillen.isRightDerivedFunctor_totalRightDerived LC LD adj) _ inferInstance
  let _ : IsIso (LD.map r) := (weakEquivalence_iff_isIso_map LD r).1 inferInstance
  let _ : IsIso (LC.map (adj.fibrantReplacementUnit X)) :=
    (weakEquivalence_iff_isIso_map LC _).1 (hu X hX)
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map r) := inferInstance
  have hd : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X)
      (LD.obj (FibrantObject.HoCat.resolutionObj (F.obj X)))
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map r)) := by
    rw [adj.derived_homEquiv_comp LC LD r]
    dsimp only [r]
    rw [← adj.fibrantReplacementUnit_eq_homEquiv]
    infer_instance
  rw [Adjunction.homEquiv_apply] at hd
  let _ : IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X) ≫
    (Quillen.totalRightDerived LC LD adj).map
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map r)) := hd
  exact IsIso.of_isIso_comp_right ((Quillen.derived LC LD adj).unit.app (LC.obj X))
    ((Quillen.totalRightDerived LC LD adj).map
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫ LD.map r))

/-- Weakness of every cofibrant-replacement counit makes the derived counit invertible at each
localized fibrant object. -/
theorem isIso_derived_counit_of_cofibrantReplacementCounit
    (hc : ∀ Y : D, IsFibrant Y → WeakEquivalence (adj.cofibrantReplacementCounit Y))
    {Y : D} (hY : IsFibrant Y) :
    IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y)) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let X := CofibrantObject.HoCat.resolutionObj (G.obj Y)
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived LC LD F) X inferInstance
  let _ : IsIso ((Quillen.totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (Quillen.isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LC.map (CofibrantObject.HoCat.pResolutionObj (G.obj Y))) :=
    (weakEquivalence_iff_isIso_map LC _).1 inferInstance
  let _ : IsIso (LD.map (adj.cofibrantReplacementCounit Y)) :=
    (weakEquivalence_iff_isIso_map LD _).1 (hc Y hY)
  let _ : IsIso ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
    LD.map (adj.cofibrantReplacementCounit Y)) := inferInstance
  have hd : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
        LD.map (adj.cofibrantReplacementCounit Y))) := by
    rw [adj.derived_homEquiv_comp LC LD (adj.cofibrantReplacementCounit Y),
      adj.homEquiv_cofibrantReplacementCounit]
    infer_instance
  let _ : IsIso ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
    ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
      LD.map (adj.cofibrantReplacementCounit Y))) := hd
  have hm : IsIso ((Quillen.totalLeftDerived LC LD F).map
      ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
        ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
          LD.map (adj.cofibrantReplacementCounit Y))) ≫
      (Quillen.derived LC LD adj).counit.app (LD.obj Y)) := by
    have heq := Adjunction.homEquiv_symm_apply (Quillen.derived LC LD adj)
      (LC.obj X) (LD.obj Y) ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
        ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
          LD.map (adj.cofibrantReplacementCounit Y)))
    rw [← heq, Equiv.symm_apply_apply]
    infer_instance
  let _ : IsIso ((Quillen.totalLeftDerived LC LD F).map
    ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
        LD.map (adj.cofibrantReplacementCounit Y))) ≫
    (Quillen.derived LC LD adj).counit.app (LD.obj Y)) := hm
  exact IsIso.of_isIso_comp_left ((Quillen.totalLeftDerived LC LD F).map
    ((Quillen.derived LC LD adj).homEquiv (LC.obj X) (LD.obj Y)
      ((Quillen.totalLeftDerivedCounit LC LD F).app X ≫
        LD.map (adj.cofibrantReplacementCounit Y))))
    ((Quillen.derived LC LD adj).counit.app (LD.obj Y))

omit [IsLeftQuillen F] in
/-- The direct adjunct criterion implies both replacement-composite conditions. -/
theorem replacement_weakEquivalences_of_weakEquivalence_homEquiv
    (h : ∀ {X : C} {Y : D}, IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
      WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f)) :
    (∀ X : C, IsCofibrant X → WeakEquivalence (adj.fibrantReplacementUnit X)) ∧
    (∀ Y : D, IsFibrant Y → WeakEquivalence (adj.cofibrantReplacementCounit Y)) := by
  constructor
  · intro X hX
    rw [adj.fibrantReplacementUnit_eq_homEquiv]
    exact (h hX inferInstance (FibrantObject.HoCat.iResolutionObj (F.obj X))).1 inferInstance
  · intro Y hY
    apply (h (X := CofibrantObject.HoCat.resolutionObj (G.obj Y)) inferInstance hY
      (adj.cofibrantReplacementCounit Y)).2
    rw [adj.homEquiv_cofibrantReplacementCounit]
    infer_instance

/-- A Quillen adjunction is a Quillen equivalence exactly when a map from a cofibrant object
under the left adjoint to a fibrant object is a weak equivalence iff its adjunct is one. -/
theorem isQuillenEquivalence_iff_weakEquivalence_homEquiv :
    adj.IsQuillenEquivalence ↔
      ∀ {X : C} {Y : D}, IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
        WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f) := by
  let QC := (weakEquivalences C).Q
  let QD := (weakEquivalences D).Q
  rw [adj.isQuillenEquivalence_iff_derived_unit_counit QC QD]
  constructor
  · rintro ⟨hu, hc⟩ X Y hX hY f
    exact ⟨adj.weakEquivalence_homEquiv_of_weakEquivalence_of_derived_unit QC QD hu hX hY f,
      adj.weakEquivalence_of_weakEquivalence_homEquiv_of_derived_counit QC QD hc hX hY f⟩
  · intro h
    obtain ⟨hu, hc⟩ := adj.replacement_weakEquivalences_of_weakEquivalence_homEquiv h
    exact ⟨fun _ hX ↦ adj.isIso_derived_unit_of_fibrantReplacementUnit QC QD hu hX,
      fun _ hY ↦ adj.isIso_derived_counit_of_cofibrantReplacementCounit QC QD hc hY⟩

/-- The replacement-composite characterization of a Quillen equivalence. -/
theorem isQuillenEquivalence_iff_replacement_weakEquivalences :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X → WeakEquivalence (adj.fibrantReplacementUnit X)) ∧
      (∀ Y : D, IsFibrant Y → WeakEquivalence (adj.cofibrantReplacementCounit Y)) := by
  let QC := (weakEquivalences C).Q
  let QD := (weakEquivalences D).Q
  constructor
  · intro h
    exact adj.replacement_weakEquivalences_of_weakEquivalence_homEquiv
      ((adj.isQuillenEquivalence_iff_weakEquivalence_homEquiv).1 h)
  · rintro ⟨hu, hc⟩
    rw [adj.isQuillenEquivalence_iff_derived_unit_counit QC QD]
    exact ⟨fun _ hX ↦ adj.isIso_derived_unit_of_fibrantReplacementUnit QC QD hu hX,
      fun _ hY ↦ adj.isIso_derived_counit_of_cofibrantReplacementCounit QC QD hc hY⟩

end DerivedCharacterizations

end

end CategoryTheory.Adjunction
