/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Quillen equivalences

A Quillen adjunction is a Quillen equivalence when its left adjoint induces an equivalence after
localization on cofibrant objects. We expose the induced localizer morphism, its comparison with
the canonical total left derived functor, and characterize Quillen equivalences by transposed weak
equivalences and by the derived unit and counit.
-/

public section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

noncomputable section

namespace Quillen

variable {F : C ⥤ D} {G : D ⥤ C}

/-- The localizer morphism induced on cofibrant objects by a left Quillen functor. -/
@[expose, simps]
noncomputable def localizerMorphism (F : C ⥤ D) [IsLeftQuillen F] :
    LocalizerMorphism (weakEquivalences (CofibrantObject C)) (weakEquivalences D) where
  functor := CofibrantObject.ι ⋙ F
  map := by
    intro X Y f hf
    rw [MorphismProperty.inverseImage_iff]
    -- The restricted functor sends a cofibrant-subcategory morphism to `F.map f.hom`.
    change weakEquivalences D (F.map f.hom)
    rw [← weakEquivalence_iff, weakEquivalence_iff_of_objectProperty] at hf
    rw [← weakEquivalence_iff]
    let _ : WeakEquivalence f.hom := hf
    exact ⟨map_mem_of_weakEquivalence_of_isCofibrant F (weakEquivalences D)
      (fun {_ _} g _ _ hCof hWE ↦
        (IsLeftQuillen.map_trivialCofibration F g
          ((mem_trivialCofibrations_iff g).2 ⟨hCof, hWE⟩)).2) f.hom⟩

/-- The underlying functor of the cofibrant localizer morphism is the restriction of `F`. -/
noncomputable def localizerMorphismIso (F : C ⥤ D) [IsLeftQuillen F] :
    (localizerMorphism F).functor ≅ CofibrantObject.ι ⋙ F :=
  Iso.refl _

/-- The replacement-unit composite associated to an object of the source. -/
noncomputable def replacementUnit (adj : F ⊣ G) (X : C) :
    X ⟶ G.obj (FibrantObject.HoCat.resolutionObj (F.obj X)) :=
  adj.unit.app X ≫ G.map (FibrantObject.HoCat.iResolutionObj (F.obj X))

/-- The replacement-counit composite associated to an object of the target. -/
noncomputable def replacementCounit (adj : F ⊣ G) (Y : D) :
    F.obj (CofibrantObject.HoCat.resolutionObj (G.obj Y)) ⟶ Y :=
  F.map (CofibrantObject.HoCat.pResolutionObj (G.obj Y)) ≫ adj.counit.app Y

variable {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- The derived unit is compatible with an arbitrary map out of the left adjoint and its
adjunct, after inserting the canonical derived-functor comparison maps. -/
theorem derived_unit_comp_map (adj : F ⊣ G) [IsLeftQuillen F]
    {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    (derived LC LD adj).unit.app (LC.obj X) ≫
        (totalRightDerived LC LD adj).map
          ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f) =
      LC.map (adj.unit.app X ≫ G.map f) ≫ (totalRightDerivedUnit LC LD adj).app Y := by
  calc
    _ = ((derived LC LD adj).unit.app (LC.obj X) ≫
          (totalRightDerived LC LD adj).map ((totalLeftDerivedCounit LC LD F).app X)) ≫
        (totalRightDerived LC LD adj).map (LD.map f) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (LC.map (adj.unit.app X) ≫
          (totalRightDerivedUnit LC LD adj).app (F.obj X)) ≫
        (totalRightDerived LC LD adj).map (LD.map f) := by
      rw [derived_unit_comp]
    _ = LC.map (adj.unit.app X) ≫
        (LC.map (G.map f) ≫ (totalRightDerivedUnit LC LD adj).app Y) := by
      have h := (totalRightDerivedUnit LC LD adj).naturality f
      simp only [Functor.comp_map] at h
      rw [Category.assoc, ← h]
    _ = _ := by rw [LC.map_comp, Category.assoc]

/-- The derived counit is compatible with an arbitrary map into the right adjoint and its
transpose, after inserting the canonical derived-functor comparison maps. -/
theorem derived_counit_comp_map (adj : F ⊣ G) [IsLeftQuillen F]
    {X : C} {Y : D} (g : X ⟶ G.obj Y) :
    (totalLeftDerived LC LD F).map
          (LC.map g ≫ (totalRightDerivedUnit LC LD adj).app Y) ≫
        (derived LC LD adj).counit.app (LD.obj Y) =
      (totalLeftDerivedCounit LC LD F).app X ≫
        LD.map ((adj.homEquiv X Y).symm g) := by
  calc
    _ = (totalLeftDerived LC LD F).map (LC.map g) ≫
        ((totalLeftDerived LC LD F).map ((totalRightDerivedUnit LC LD adj).app Y) ≫
          (derived LC LD adj).counit.app (LD.obj Y)) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (totalLeftDerived LC LD F).map (LC.map g) ≫
        ((totalLeftDerivedCounit LC LD F).app (G.obj Y) ≫ LD.map (adj.counit.app Y)) := by
      rw [derived_map_counit]
    _ = ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map (F.map g)) ≫
        LD.map (adj.counit.app Y) := by
      have h := (totalLeftDerivedCounit LC LD F).naturality g
      simp only [Functor.comp_map] at h
      rw [← Category.assoc, h]
    _ = _ := by rw [Adjunction.homEquiv_counit, LD.map_comp, Category.assoc]


/-- The canonical replacement-unit condition implies that the derived unit is invertible at a
localized cofibrant object. -/
theorem isIso_derived_unit_of_replacementUnit (adj : F ⊣ G) [IsLeftQuillen F]
    (X : C) (hX : IsCofibrant X) (h : WeakEquivalence (replacementUnit adj X)) :
    IsIso ((derived LC LD adj).unit.app (LC.obj X)) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let Y := FibrantObject.HoCat.resolutionObj (F.obj X)
  let f := FibrantObject.HoCat.iResolutionObj (F.obj X)
  have hY : IsFibrant Y := inferInstance
  have hf : WeakEquivalence f := inferInstance
  have ha : WeakEquivalence (adj.unit.app X ≫ G.map f) := by
    simpa only [replacementUnit] using h
  let _ : IsIso ((totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LD.map f) := (weakEquivalence_iff_isIso_map LD f).1 hf
  let _ : IsIso (LC.map (adj.unit.app X ≫ G.map f)) :=
    (weakEquivalence_iff_isIso_map LC _).1 ha
  have hcomp : IsIso ((derived LC LD adj).unit.app (LC.obj X) ≫
      (totalRightDerived LC LD adj).map
        ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) := by
    rw [derived_unit_comp_map LC LD adj f]
    infer_instance
  exact IsIso.of_isIso_comp_right ((derived LC LD adj).unit.app (LC.obj X))
    ((totalRightDerived LC LD adj).map
      ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f))

/-- The direct adjunct criterion implies the derived-unit condition on cofibrant objects. -/
theorem isIso_derived_unit_of_adjunct (adj : F ⊣ G) [IsLeftQuillen F]
    (h : ∀ (X : C) (Y : D), IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
      WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f))
    (X : C) (hX : IsCofibrant X) : IsIso ((derived LC LD adj).unit.app (LC.obj X)) := by
  apply isIso_derived_unit_of_replacementUnit LC LD adj X hX
  let f := FibrantObject.HoCat.iResolutionObj (F.obj X)
  have hf : WeakEquivalence f := inferInstance
  have ha := (h X _ hX inferInstance f).1 hf
  simpa only [replacementUnit, Adjunction.homEquiv_unit] using ha

/-- The canonical replacement-counit condition implies that the derived counit is invertible at a
localized fibrant object. -/
theorem isIso_derived_counit_of_replacementCounit (adj : F ⊣ G) [IsLeftQuillen F]
    (Y : D) (hY : IsFibrant Y) (h : WeakEquivalence (replacementCounit adj Y)) :
    IsIso ((derived LC LD adj).counit.app (LD.obj Y)) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let X := CofibrantObject.HoCat.resolutionObj (G.obj Y)
  let g := CofibrantObject.HoCat.pResolutionObj (G.obj Y)
  have hX : IsCofibrant X := inferInstance
  have hg : WeakEquivalence g := inferInstance
  have hf : WeakEquivalence ((adj.homEquiv X Y).symm g) := by
    simpa only [replacementCounit, Adjunction.homEquiv_counit] using h
  let _ : IsIso ((totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LC.map g) := (weakEquivalence_iff_isIso_map LC g).1 hg
  let _ : IsIso (LD.map ((adj.homEquiv X Y).symm g)) :=
    (weakEquivalence_iff_isIso_map LD _).1 hf
  have hcomp : IsIso ((totalLeftDerived LC LD F).map
      (LC.map g ≫ (totalRightDerivedUnit LC LD adj).app Y) ≫
        (derived LC LD adj).counit.app (LD.obj Y)) := by
    rw [derived_counit_comp_map LC LD adj g]
    infer_instance
  exact IsIso.of_isIso_comp_left ((totalLeftDerived LC LD F).map
    (LC.map g ≫ (totalRightDerivedUnit LC LD adj).app Y))
    ((derived LC LD adj).counit.app (LD.obj Y))

/-- The direct adjunct criterion implies the derived-counit condition on fibrant objects. -/
theorem isIso_derived_counit_of_adjunct (adj : F ⊣ G) [IsLeftQuillen F]
    (h : ∀ (X : C) (Y : D), IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
      WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f))
    (Y : D) (hY : IsFibrant Y) : IsIso ((derived LC LD adj).counit.app (LD.obj Y)) := by
  apply isIso_derived_counit_of_replacementCounit LC LD adj Y hY
  let g := CofibrantObject.HoCat.pResolutionObj (G.obj Y)
  have hg : WeakEquivalence g := inferInstance
  have hf := (h _ Y inferInstance hY ((adj.homEquiv _ Y).symm g)).2 (by simpa using hg)
  simpa only [replacementCounit, Adjunction.homEquiv_counit] using hf

/-- Restricted derived-unit isomorphisms extend to every object of the localized category. -/
theorem isIso_derived_unit_app (adj : F ⊣ G) [IsLeftQuillen F]
    (h : ∀ X : C, IsCofibrant X → IsIso ((derived LC LD adj).unit.app (LC.obj X)))
    (A : HC) : IsIso ((derived LC LD adj).unit.app A) := by
  let _ : LC.EssSurj := Localization.essSurj LC (weakEquivalences C)
  let X := CofibrantObject.HoCat.resolutionObj (LC.objPreimage A)
  let _ : IsIso (LC.map (CofibrantObject.HoCat.pResolutionObj (LC.objPreimage A))) :=
    (weakEquivalence_iff_isIso_map LC _).1 inferInstance
  let e : LC.obj X ≅ A :=
    asIso (LC.map (CofibrantObject.HoCat.pResolutionObj (LC.objPreimage A))) ≪≫
      LC.objObjPreimageIso A
  exact (NatTrans.isIso_app_iff_of_iso (derived LC LD adj).unit e).1 (h X inferInstance)

/-- Restricted derived-counit isomorphisms extend to every object of the localized category. -/
theorem isIso_derived_counit_app (adj : F ⊣ G) [IsLeftQuillen F]
    (h : ∀ Y : D, IsFibrant Y → IsIso ((derived LC LD adj).counit.app (LD.obj Y)))
    (B : HD) : IsIso ((derived LC LD adj).counit.app B) := by
  let _ : LD.EssSurj := Localization.essSurj LD (weakEquivalences D)
  let Y := FibrantObject.HoCat.resolutionObj (LD.objPreimage B)
  let _ : IsIso (LD.map (FibrantObject.HoCat.iResolutionObj (LD.objPreimage B))) :=
    (weakEquivalence_iff_isIso_map LD _).1 inferInstance
  let e : B ≅ LD.obj Y :=
    (LD.objObjPreimageIso B).symm ≪≫
      asIso (LD.map (FibrantObject.HoCat.iResolutionObj (LD.objPreimage B)))
  exact (NatTrans.isIso_app_iff_of_iso (derived LC LD adj).counit e).2 (h Y inferInstance)

/-- The derived left adjoint is an equivalence exactly when its unit and counit are invertible
on localized cofibrant and fibrant objects, respectively. -/
theorem derived_left_isEquivalence_iff (adj : F ⊣ G) [IsLeftQuillen F] :
    (totalLeftDerived LC LD F).IsEquivalence ↔
      (∀ X : C, IsCofibrant X → IsIso ((derived LC LD adj).unit.app (LC.obj X))) ∧
      (∀ Y : D, IsFibrant Y → IsIso ((derived LC LD adj).counit.app (LD.obj Y))) := by
  constructor
  · intro h
    let _ : (totalLeftDerived LC LD F).IsEquivalence := h
    exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩
  · rintro ⟨hUnit, hCounit⟩
    let _ : ∀ A, IsIso ((derived LC LD adj).unit.app A) :=
      fun A ↦ isIso_derived_unit_app LC LD adj hUnit A
    let _ : ∀ B, IsIso ((derived LC LD adj).counit.app B) :=
      fun B ↦ isIso_derived_counit_app LC LD adj hCounit B
    exact (derived LC LD adj).toEquivalence.isEquivalence_functor

/-- If the derived unit is invertible on localized cofibrant objects, a weak equivalence under
the left adjoint has a weak-equivalence adjunct. -/
theorem weakEquivalence_adjunct_of_weakEquivalence (adj : F ⊣ G) [IsLeftQuillen F]
    (hUnit : ∀ X : C, IsCofibrant X → IsIso ((derived LC LD adj).unit.app (LC.obj X)))
    {X : C} {Y : D} (hX : IsCofibrant X) (hY : IsFibrant Y) (f : F.obj X ⟶ Y)
    (hf : WeakEquivalence f) : WeakEquivalence ((adj.homEquiv X Y) f) := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : IsIso ((derived LC LD adj).unit.app (LC.obj X)) := hUnit X hX
  let _ : IsIso ((totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  let _ : IsIso (LD.map f) := (weakEquivalence_iff_isIso_map LD f).1 hf
  have hcomp : IsIso (LC.map (adj.unit.app X ≫ G.map f) ≫
      (totalRightDerivedUnit LC LD adj).app Y) := by
    rw [← derived_unit_comp_map LC LD adj f]
    infer_instance
  have hLC : IsIso (LC.map (adj.unit.app X ≫ G.map f)) :=
    IsIso.of_isIso_comp_right (LC.map (adj.unit.app X ≫ G.map f))
      ((totalRightDerivedUnit LC LD adj).app Y)
  have ha := (weakEquivalence_iff_isIso_map LC _).2 hLC
  simpa only [Adjunction.homEquiv_unit] using ha

/-- If the derived unit and counit are invertible on localized cofibrant and fibrant objects,
a map with a weak-equivalence adjunct is itself a weak equivalence. -/
theorem weakEquivalence_of_weakEquivalence_adjunct (adj : F ⊣ G) [IsLeftQuillen F]
    (hUnit : ∀ X : C, IsCofibrant X → IsIso ((derived LC LD adj).unit.app (LC.obj X)))
    (hCounit : ∀ Y : D, IsFibrant Y → IsIso ((derived LC LD adj).counit.app (LD.obj Y)))
    {X : C} {Y : D} (hX : IsCofibrant X) (hY : IsFibrant Y) (f : F.obj X ⟶ Y)
    (ha : WeakEquivalence ((adj.homEquiv X Y) f)) : WeakEquivalence f := by
  let _ : IsRightQuillen G := (adj.isLeftQuillen_iff_isRightQuillen).1 inferInstance
  let _ : (totalLeftDerived LC LD F).IsEquivalence :=
    (derived_left_isEquivalence_iff LC LD adj).2 ⟨hUnit, hCounit⟩
  let _ : (totalRightDerived LC LD adj).IsEquivalence :=
    (derived LC LD adj).isEquivalence_right_of_isEquivalence_left
  let _ : IsIso ((derived LC LD adj).unit.app (LC.obj X)) := hUnit X hX
  let _ : IsIso ((totalLeftDerivedCounit LC LD F).app X) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
      (isLeftDerivedFunctor_totalLeftDerived LC LD F) X hX
  let _ : IsIso ((totalRightDerivedUnit LC LD adj).app Y) :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant G LD LC _ _).1
      (isRightDerivedFunctor_totalRightDerived LC LD adj) Y hY
  rw [Adjunction.homEquiv_unit] at ha
  let _ : IsIso (LC.map (adj.unit.app X ≫ G.map f)) :=
    (weakEquivalence_iff_isIso_map LC _).1 ha
  have hcomp : IsIso ((derived LC LD adj).unit.app (LC.obj X) ≫
      (totalRightDerived LC LD adj).map
        ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) := by
    rw [derived_unit_comp_map LC LD adj f]
    infer_instance
  have hmap : IsIso ((totalRightDerived LC LD adj).map
      ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f)) :=
    IsIso.of_isIso_comp_left ((derived LC LD adj).unit.app (LC.obj X))
      ((totalRightDerived LC LD adj).map
        ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f))
  have : IsIso ((totalLeftDerivedCounit LC LD F).app X ≫ LD.map f) :=
    isIso_of_reflects_iso _ (totalRightDerived LC LD adj)
  have : IsIso (LD.map f) := IsIso.of_isIso_comp_left
    ((totalLeftDerivedCounit LC LD F).app X) (LD.map f)
  exact (weakEquivalence_iff_isIso_map LD f).2 inferInstance

/-- The restricted derived unit and counit conditions are equivalent to the direct adjunct
criterion for cofibrant sources and fibrant targets. -/
theorem derived_isIso_iff_adjunct (adj : F ⊣ G) [IsLeftQuillen F] :
    ((∀ X : C, IsCofibrant X → IsIso ((derived LC LD adj).unit.app (LC.obj X))) ∧
      (∀ Y : D, IsFibrant Y → IsIso ((derived LC LD adj).counit.app (LD.obj Y)))) ↔
    ∀ (X : C) (Y : D), IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
      WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f) := by
  constructor
  · rintro ⟨hUnit, hCounit⟩ X Y hX hY f
    exact ⟨weakEquivalence_adjunct_of_weakEquivalence LC LD adj hUnit hX hY f,
      weakEquivalence_of_weakEquivalence_adjunct LC LD adj hUnit hCounit hX hY f⟩
  · intro h
    exact ⟨isIso_derived_unit_of_adjunct LC LD adj h,
      isIso_derived_counit_of_adjunct LC LD adj h⟩


/-- The counit of the total left derived functor, restricted along the cofibrant inclusion. -/
@[expose]
noncomputable def cofibrantTotalLeftDerivedCounit (F : C ⥤ D) [IsLeftQuillen F] :
    (CofibrantObject.ι ⋙ LC) ⋙ totalLeftDerived LC LD F ⟶
      (CofibrantObject.ι ⋙ F) ⋙ LD where
  app X := (totalLeftDerivedCounit LC LD F).app X.obj
  naturality _ _ f := (totalLeftDerivedCounit LC LD F).naturality f.hom

/-- A component of the restricted total-derived counit is the original counit component. -/
@[simp]
theorem cofibrantTotalLeftDerivedCounit_app (F : C ⥤ D) [IsLeftQuillen F]
    (X : CofibrantObject C) :
    (cofibrantTotalLeftDerivedCounit LC LD F).app X =
      (totalLeftDerivedCounit LC LD F).app X.obj :=
  rfl

/-- The restricted total-derived counit is a natural isomorphism. -/
theorem isIso_cofibrantTotalLeftDerivedCounit (F : C ⥤ D) [IsLeftQuillen F] :
    IsIso (cofibrantTotalLeftDerivedCounit LC LD F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have h := (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant F LC LD _ _).1
    (isLeftDerivedFunctor_totalLeftDerived LC LD F) X.obj X.property
  simpa only [cofibrantTotalLeftDerivedCounit_app, Functor.comp_obj,
    ObjectProperty.ι_obj] using h

/-- The total left derived functor remains left derived along the cofibrant inclusion. -/
theorem isLeftDerivedFunctor_totalLeftDerived_cofibrant (F : C ⥤ D) [IsLeftQuillen F] :
    (totalLeftDerived LC LD F).IsLeftDerivedFunctor
      (cofibrantTotalLeftDerivedCounit LC LD F) (weakEquivalences (CofibrantObject C)) := by
  let _ : IsIso (cofibrantTotalLeftDerivedCounit LC LD F) :=
    isIso_cofibrantTotalLeftDerivedCounit LC LD F
  exact Functor.isLeftDerivedFunctor_of_inverts (weakEquivalences (CofibrantObject C))
    (totalLeftDerived LC LD F) (asIso (cofibrantTotalLeftDerivedCounit LC LD F))

/-- The commuting-square isomorphism of the localizer-induced functor, with its target
written as the literal restriction of `F` followed by `LD`. -/
@[expose]
noncomputable def localizedFunctorCounitIso (F : C ⥤ D) [IsLeftQuillen F] :
    (CofibrantObject.ι ⋙ LC) ⋙
        (localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD ≅
      (CofibrantObject.ι ⋙ F) ⋙ LD :=
  (CatCommSq.iso (localizerMorphism F).functor (CofibrantObject.ι ⋙ LC) LD
      ((localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD)).symm ≪≫
    Functor.isoWhiskerRight (localizerMorphismIso F) LD

/-- The counit of the functor induced by the cofibrant localizer morphism. -/
@[expose]
noncomputable def localizedFunctorCounit (F : C ⥤ D) [IsLeftQuillen F] :
    (CofibrantObject.ι ⋙ LC) ⋙
        (localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD ⟶
      (CofibrantObject.ι ⋙ F) ⋙ LD :=
  (localizedFunctorCounitIso LC LD F).hom

/-- The localizer-induced functor is left derived along the cofibrant inclusion. -/
theorem isLeftDerivedFunctor_localizedFunctor (F : C ⥤ D) [IsLeftQuillen F] :
    ((localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD).IsLeftDerivedFunctor
      (localizedFunctorCounit LC LD F) (weakEquivalences (CofibrantObject C)) :=
  Functor.isLeftDerivedFunctor_of_inverts (weakEquivalences (CofibrantObject C))
    ((localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD)
    (localizedFunctorCounitIso LC LD F)

/-- Derived-functor uniqueness identifies the localizer-induced functor with the canonical total
left derived functor. -/
noncomputable def localizedFunctorIsoTotalLeftDerived (F : C ⥤ D) [IsLeftQuillen F] :
    (localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD ≅
      totalLeftDerived LC LD F := by
  let _ := isLeftDerivedFunctor_localizedFunctor LC LD F
  let _ := isLeftDerivedFunctor_totalLeftDerived_cofibrant LC LD F
  exact Functor.leftDerivedUnique
    (LF := (localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD)
    (LF' := totalLeftDerived LC LD F) (localizedFunctorCounit LC LD F)
    (cofibrantTotalLeftDerivedCounit LC LD F) (weakEquivalences (CofibrantObject C))

/-- The localizer/derived-functor comparison is compatible with the two derived counits. -/
theorem localizedFunctorIsoTotalLeftDerived_hom_fac (F : C ⥤ D) [IsLeftQuillen F] :
    Functor.whiskerLeft (CofibrantObject.ι ⋙ LC)
        (localizedFunctorIsoTotalLeftDerived LC LD F).hom ≫
      cofibrantTotalLeftDerivedCounit LC LD F = localizedFunctorCounit LC LD F := by
  let _ := isLeftDerivedFunctor_localizedFunctor LC LD F
  let _ := isLeftDerivedFunctor_totalLeftDerived_cofibrant LC LD F
  simp [localizedFunctorIsoTotalLeftDerived]

/-- The cofibrant localizer morphism is a localized equivalence exactly when the canonical total
left derived functor is an equivalence. -/
theorem isLocalizedEquivalence_iff_totalLeftDerived (F : C ⥤ D) [IsLeftQuillen F] :
    (localizerMorphism F).IsLocalizedEquivalence ↔ (totalLeftDerived LC LD F).IsEquivalence := by
  let e := localizedFunctorIsoTotalLeftDerived LC LD F
  constructor
  · intro h
    let _ : (localizerMorphism F).IsLocalizedEquivalence := h
    let _ : ((localizerMorphism F).localizedFunctor
      (CofibrantObject.ι ⋙ LC) LD).IsEquivalence :=
      (localizerMorphism F).isEquivalence (CofibrantObject.ι ⋙ LC) LD _
    exact Functor.isEquivalence_of_iso e
  · intro h
    let _ : (totalLeftDerived LC LD F).IsEquivalence := h
    let _ : ((localizerMorphism F).localizedFunctor
      (CofibrantObject.ι ⋙ LC) LD).IsEquivalence := Functor.isEquivalence_of_iso e.symm
    exact LocalizerMorphism.IsLocalizedEquivalence.mk' (localizerMorphism F)
      (CofibrantObject.ι ⋙ LC) LD
      ((localizerMorphism F).localizedFunctor (CofibrantObject.ι ⋙ LC) LD)

end Quillen

end

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- A Quillen adjunction is a Quillen equivalence when its left adjoint induces a localized
equivalence from the cofibrant objects of the source to the target. -/
class IsQuillenEquivalence (adj : F ⊣ G) [IsLeftQuillen F] : Prop where
  isLocalizedEquivalence : (HomotopicalAlgebra.Quillen.localizerMorphism F).IsLocalizedEquivalence

/-- Construct a Quillen equivalence from its defining localized-equivalence condition. -/
theorem isQuillenEquivalence_of_isLocalizedEquivalence (adj : F ⊣ G) [IsLeftQuillen F]
    (h : (HomotopicalAlgebra.Quillen.localizerMorphism F).IsLocalizedEquivalence) :
    adj.IsQuillenEquivalence :=
  ⟨h⟩

/-- The defining localized-equivalence condition of a Quillen equivalence. -/
theorem isLocalizedEquivalence (adj : F ⊣ G) [IsLeftQuillen F] [adj.IsQuillenEquivalence] :
    (HomotopicalAlgebra.Quillen.localizerMorphism F).IsLocalizedEquivalence :=
  IsQuillenEquivalence.isLocalizedEquivalence adj

variable {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- A Quillen adjunction is a Quillen equivalence exactly when its canonical total left derived
functor is an equivalence of categories. -/
theorem isQuillenEquivalence_iff_derived_left (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔ (Quillen.totalLeftDerived LC LD F).IsEquivalence := by
  constructor
  · intro h
    let _ : adj.IsQuillenEquivalence := h
    exact (Quillen.isLocalizedEquivalence_iff_totalLeftDerived LC LD F).1
      adj.isLocalizedEquivalence
  · intro h
    exact adj.isQuillenEquivalence_of_isLocalizedEquivalence
      ((Quillen.isLocalizedEquivalence_iff_totalLeftDerived LC LD F).2 h)

/-- A Quillen adjunction is a Quillen equivalence exactly when its canonical total right derived
functor is an equivalence of categories. -/
theorem isQuillenEquivalence_iff_derived_right (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔ (Quillen.totalRightDerived LC LD adj).IsEquivalence := by
  rw [adj.isQuillenEquivalence_iff_derived_left LC LD]
  constructor
  · intro h
    let _ : (Quillen.totalLeftDerived LC LD F).IsEquivalence := h
    exact (Quillen.derived LC LD adj).isEquivalence_right_of_isEquivalence_left
  · intro h
    let _ : (Quillen.totalRightDerived LC LD adj).IsEquivalence := h
    exact (Quillen.derived LC LD adj).isEquivalence_left_of_isEquivalence_right

/-- A Quillen adjunction is a Quillen equivalence exactly when the derived unit is invertible on
localized cofibrant objects and the derived counit is invertible on localized fibrant objects. -/
theorem isQuillenEquivalence_iff_derived_isIso (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X →
        IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X))) ∧
      (∀ Y : D, IsFibrant Y →
        IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y))) :=
  (adj.isQuillenEquivalence_iff_derived_left LC LD).trans
    (Quillen.derived_left_isEquivalence_iff LC LD adj)

/-- A Quillen adjunction is a Quillen equivalence exactly when a map from the left adjoint at a
cofibrant object to a fibrant object is a weak equivalence precisely when its adjunct is one. -/
theorem isQuillenEquivalence_iff_adjunct (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      ∀ (X : C) (Y : D), IsCofibrant X → IsFibrant Y → ∀ f : F.obj X ⟶ Y,
        WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f) :=
  (adj.isQuillenEquivalence_iff_derived_isIso
    (weakEquivalences C).Q (weakEquivalences D).Q).trans
    (Quillen.derived_isIso_iff_adjunct
      (weakEquivalences C).Q (weakEquivalences D).Q adj)

/-- A Quillen adjunction is a Quillen equivalence exactly when its canonical replacement-unit
composites are weak equivalences at cofibrant objects and its replacement-counit composites are
weak equivalences at fibrant objects. -/
theorem isQuillenEquivalence_iff_replacement (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X → WeakEquivalence (Quillen.replacementUnit adj X)) ∧
      (∀ Y : D, IsFibrant Y → WeakEquivalence (Quillen.replacementCounit adj Y)) := by
  constructor
  · intro h
    have ha := (adj.isQuillenEquivalence_iff_adjunct).1 h
    constructor
    · intro X hX
      let f := FibrantObject.HoCat.iResolutionObj (F.obj X)
      have hf : WeakEquivalence f := inferInstance
      have h := (ha X _ hX inferInstance f).1 hf
      simpa only [Quillen.replacementUnit, Adjunction.homEquiv_unit] using h
    · intro Y hY
      let g := CofibrantObject.HoCat.pResolutionObj (G.obj Y)
      have hg : WeakEquivalence g := inferInstance
      have h := (ha _ Y inferInstance hY ((adj.homEquiv _ Y).symm g)).2 (by simpa using hg)
      simpa only [Quillen.replacementCounit, Adjunction.homEquiv_counit] using h
  · rintro ⟨hUnit, hCounit⟩
    apply (adj.isQuillenEquivalence_iff_derived_isIso
      (weakEquivalences C).Q (weakEquivalences D).Q).2
    exact ⟨fun X hX ↦ Quillen.isIso_derived_unit_of_replacementUnit
        (weakEquivalences C).Q (weakEquivalences D).Q adj X hX (hUnit X hX),
      fun Y hY ↦ Quillen.isIso_derived_counit_of_replacementCounit
        (weakEquivalences C).Q (weakEquivalences D).Q adj Y hY (hCounit Y hY)⟩

/-- The identity adjunction on a model category is a Quillen equivalence. -/
instance isQuillenEquivalence_id (C : Type u) [Category.{v} C] [ModelCategory C] :
    (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillenEquivalence := by
  apply (CategoryTheory.Adjunction.id.isQuillenEquivalence_iff_adjunct).2
  intro X Y _ _ f
  -- The identity adjunction sends a map to itself under `homEquiv`.
  rw [Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
  simp only [Functor.id_obj, Category.id_comp]

end CategoryTheory.Adjunction
