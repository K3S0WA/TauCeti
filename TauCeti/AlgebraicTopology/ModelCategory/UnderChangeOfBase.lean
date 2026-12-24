/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Derived change of base for under-categories

For a map `x : X ⟶ Y` in a model category, precomposition is right Quillen and its left adjoint is
pushout along `x`. We compute the unit of the resulting derived adjunction on cofibrant
under-objects, prove conservativity of the right-derived precomposition functor, and compare
composites by a natural isomorphism. Brown's lemma then shows that the derived pushout is an
equivalence whenever `x` is a weak equivalence between cofibrant objects.

The proof uses categorical equivalences, not equalities or strict isomorphisms between the
localized categories. In particular, the composition comparison is a natural isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v vH u uH

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The canonical localization of the weak equivalences in an under-category. -/
abbrev underHomotopyCategory (X : C) := (weakEquivalences (Under X)).Localization

/-- The canonical localization functor on an under-category. -/
abbrev underLocalization (X : C) : Under X ⥤ underHomotopyCategory X :=
  (weakEquivalences (Under X)).Q

local instance underPushoutIsLeftQuillen {X Y : C} (x : X ⟶ Y) :
    IsLeftQuillen (Under.pushout x) := (Under.mapPushoutAdj x).isLeftQuillen

/-- The total right-derived functor of precomposition along a map. -/
noncomputable def underRightDerivedMap {X Y : C} (x : X ⟶ Y) :
    underHomotopyCategory Y ⥤ underHomotopyCategory X :=
  Quillen.totalRightDerived (underLocalization X) (underLocalization Y)
    (Under.mapPushoutAdj x)

/-- Precomposition preserves weak equivalences, so its total right-derived unit is invertible. -/
lemma isIso_totalRightDerivedUnit_mapPushoutAdj {X Y : C} (x : X ⟶ Y) :
    IsIso (Quillen.totalRightDerivedUnit (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)) := by
  have hG : (weakEquivalences (Under Y)).IsInvertedBy
      (Under.map x ⋙ underLocalization X) := by
    intro A B f hf
    apply Localization.inverts (underLocalization X) (weakEquivalences (Under X))
    rw [weakEquivalences_under_def, MorphismProperty.under_iff] at hf ⊢
    simpa only [Functor.comp_map, Under.map_map_right] using hf
  exact (Functor.isRightDerivedFunctor_iff_of_inverts _ _ hG).1
    (Quillen.isRightDerivedFunctor_totalRightDerived (underLocalization X)
      (underLocalization Y) (Under.mapPushoutAdj x))

/-- An under-object is cofibrant exactly when its structure map is a cofibration. -/
lemma isCofibrant_under_iff {X : C} (Z : Under X) :
    IsCofibrant Z ↔ Cofibration Z.hom := by
  rw [isCofibrant_iff_of_isInitial
    (CategoryTheory.Under.homMk Z.hom (by simp) : Under.mk (𝟙 X) ⟶ Z)
    Under.mkIdInitial, cofibrations_under_iff]
  rfl

/-- On a cofibrant under-object, the derived unit of the pushout-precomposition adjunction is
invertible exactly when the ordinary adjunction unit is a weak equivalence. -/
lemma isIso_derived_unit_mapPushoutAdj_iff {X Y : C} (x : X ⟶ Y) (Z : Under X)
    (hZ : IsCofibrant Z) :
    IsIso ((Quillen.derived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).unit.app ((underLocalization X).obj Z)) ↔
      WeakEquivalence ((Under.mapPushoutAdj x).unit.app Z) := by
  let _ : IsCofibrant Z := hZ
  let _ : (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsLeftDerivedFunctor
      (Quillen.totalLeftDerivedCounit (underLocalization X) (underLocalization Y)
        (Under.pushout x)) (weakEquivalences (Under X)) :=
    Quillen.isLeftDerivedFunctor_totalLeftDerived (underLocalization X)
      (underLocalization Y) (Under.pushout x)
  let _ : IsIso ((Quillen.totalLeftDerivedCounit (underLocalization X)
      (underLocalization Y) (Under.pushout x)).app Z) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant (Under.pushout x)
      (underLocalization X) (underLocalization Y) _ _).1
      (Quillen.isLeftDerivedFunctor_totalLeftDerived (underLocalization X)
        (underLocalization Y) (Under.pushout x)) Z hZ
  let _ : IsIso (Quillen.totalRightDerivedUnit (underLocalization X)
      (underLocalization Y) (Under.mapPushoutAdj x)) :=
    isIso_totalRightDerivedUnit_mapPushoutAdj x
  rw [weakEquivalence_iff_isIso_map (underLocalization X)
    ((Under.mapPushoutAdj x).unit.app Z)]
  rw [← isIso_comp_right_iff ((Quillen.derived (underLocalization X)
      (underLocalization Y) (Under.mapPushoutAdj x)).unit.app
      ((underLocalization X).obj Z))
    ((Quillen.totalRightDerived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).map ((Quillen.totalLeftDerivedCounit
      (underLocalization X) (underLocalization Y) (Under.pushout x)).app Z)),
    Quillen.derived_unit_comp, isIso_comp_right_iff]

private abbrev bifRes {D : Type uH} [Category.{vH} D] [ModelCategory D] (Z : D) : D :=
  FibrantObject.HoCat.resolutionObj (CofibrantObject.HoCat.resolutionObj Z)

private noncomputable def bifResIso {D : Type u} [Category.{v} D] [ModelCategory D]
    {H : Type uH} [Category.{vH} H] (L : D ⥤ H) [L.IsLocalization (weakEquivalences D)]
    (Z : D) : L.obj (bifRes Z) ≅ L.obj Z := by
  let _ : IsIso (L.map (FibrantObject.HoCat.iResolutionObj
      (CofibrantObject.HoCat.resolutionObj Z))) :=
    Localization.inverts L (weakEquivalences D) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let _ : IsIso (L.map (CofibrantObject.HoCat.pResolutionObj Z)) :=
    Localization.inverts L (weakEquivalences D) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  exact (asIso (L.map (FibrantObject.HoCat.iResolutionObj
    (CofibrantObject.HoCat.resolutionObj Z)))).symm ≪≫
    asIso (L.map (CofibrantObject.HoCat.pResolutionObj Z))

private noncomputable def bifModelIso {D : Type u} [Category.{v} D] [ModelCategory D]
    {H : Type uH} [Category.{vH} H] (L : D ⥤ H) [L.IsLocalization (weakEquivalences D)]
    [L.EssSurj] (A : H) : L.obj (bifRes (L.objPreimage A)) ≅ A :=
  bifResIso L _ ≪≫ L.objObjPreimageIso A

private lemma exists_bifibrant_map {D : Type u} [Category.{v} D] [ModelCategory D]
    {H : Type uH} [Category.{vH} H] (L : D ⥤ H) [L.IsLocalization (weakEquivalences D)]
    [L.EssSurj] {A B : H} (f : A ⟶ B) :
    ∃ (X Y : D) (g : X ⟶ Y), IsCofibrant X ∧ IsFibrant X ∧
      IsCofibrant Y ∧ IsFibrant Y ∧
      Nonempty (CategoryTheory.Arrow.mk (L.map g) ≅ CategoryTheory.Arrow.mk f) := by
  let X := bifRes (L.objPreimage A)
  let Y := bifRes (L.objPreimage B)
  let eX : L.obj X ≅ A := bifModelIso L A
  let eY : L.obj Y ≅ B := bifModelIso L B
  let m : L.obj X ⟶ L.obj Y := eX.hom ≫ f ≫ eY.inv
  obtain ⟨g, hg⟩ := (map_surjective_of_isLocalization L X Y) m
  refine ⟨X, Y, g, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨CategoryTheory.Arrow.isoMk eX eY ?_⟩⟩
  change eX.hom ≫ f = L.map g ≫ eY.hom
  rw [hg]
  dsimp [m]
  simp

/-- The total right-derived precomposition functor reflects isomorphisms. -/
lemma underRightDerivedMap_reflectsIsomorphisms {X Y : C} (x : X ⟶ Y) :
    (Quillen.totalRightDerived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).ReflectsIsomorphisms := by
  let LD := underLocalization Y
  let LC := underLocalization X
  let G := Under.map x
  let RG := Quillen.totalRightDerived LC LD (Under.mapPushoutAdj x)
  let β := Quillen.totalRightDerivedUnit LC LD (Under.mapPushoutAdj x)
  let _ : LD.EssSurj := Localization.essSurj LD (weakEquivalences (Under Y))
  let _ : IsIso β := isIso_totalRightDerivedUnit_mapPushoutAdj x
  constructor
  intro A B f hf
  let _ : IsIso (RG.map f) := hf
  obtain ⟨A', B', g, _, _, _, _, ⟨e⟩⟩ := exists_bifibrant_map LD f
  have hRg : IsIso (RG.map (LD.map g)) :=
    ((isomorphisms _).arrow_mk_iso_iff (RG.mapArrow.mapIso e)).2 hf
  have hLG : IsIso (LC.map (G.map g)) := by
    rw [← isIso_comp_right_iff (LC.map (G.map g)) (β.app B')]
    have hn := β.naturality g
    change LC.map (G.map g) ≫ β.app B' = β.app A' ≫ RG.map (LD.map g) at hn
    rw [hn, isIso_comp_left_iff]
    exact hRg
  have hgG : WeakEquivalence (G.map g) := (weakEquivalence_iff_isIso_map LC _).2 hLG
  have hg : WeakEquivalence g := by
    rw [weakEquivalences_under_iff] at hgG ⊢
    simpa only [G, Under.map_map_right] using hgG
  have hLD : IsIso (LD.map g) := (weakEquivalence_iff_isIso_map LD g).1 hg
  exact ((isomorphisms _).arrow_mk_iso_iff e).1 hLD

/-- If the derived unit is pointwise invertible, the total left-derived pushout is an
equivalence. -/
lemma isEquivalence_totalLeftDerived_underPushout_of_derived_unit {X Y : C} (x : X ⟶ Y)
    (hu : ∀ A, IsIso ((Quillen.derived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).unit.app A)) :
    (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsEquivalence := by
  let adj := Quillen.derived (underLocalization X) (underLocalization Y)
    (Under.mapPushoutAdj x)
  let R := Quillen.totalRightDerived (underLocalization X) (underLocalization Y)
    (Under.mapPushoutAdj x)
  let _ : R.ReflectsIsomorphisms := underRightDerivedMap_reflectsIsomorphisms x
  let _ : ∀ A, IsIso (adj.unit.app A) := hu
  let _ : ∀ B, IsIso (adj.counit.app B) := fun B => by
    let _ : IsIso (adj.unit.app (R.obj B) ≫ R.map (adj.counit.app B)) := by
      rw [adj.right_triangle_components]
      exact CategoryTheory.IsIso.id _
    let _ : IsIso (R.map (adj.counit.app B)) :=
      IsIso.of_isIso_comp_left (adj.unit.app (R.obj B)) _
    exact isIso_of_reflects_iso _ R
  exact adj.toEquivalence.isEquivalence_functor

private lemma isIso_derived_unit_of_cofibrant {X Y : C} (x : X ⟶ Y)
    (h : ∀ Z : Under X, IsCofibrant Z →
      WeakEquivalence ((Under.mapPushoutAdj x).unit.app Z)) :
    ∀ A, IsIso ((Quillen.derived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).unit.app A) := by
  let LC := underLocalization X
  let _ : LC.EssSurj := Localization.essSurj LC (weakEquivalences (Under X))
  intro A
  let Z := CofibrantObject.HoCat.resolutionObj (LC.objPreimage A)
  let _ : IsIso (LC.map (CofibrantObject.HoCat.pResolutionObj (LC.objPreimage A))) :=
    Localization.inverts LC (weakEquivalences (Under X)) _ (by
      rw [← weakEquivalence_iff]
      infer_instance)
  let e : LC.obj Z ≅ A :=
    asIso (LC.map (CofibrantObject.HoCat.pResolutionObj (LC.objPreimage A))) ≪≫
      LC.objObjPreimageIso A
  apply (NatTrans.isIso_app_iff_of_iso _ e).1
  exact (isIso_derived_unit_mapPushoutAdj_iff x Z inferInstance).2 (h Z inferInstance)

/-- Pushout of a trivial cofibration induces an equivalence of localized under-categories. -/
lemma isEquivalence_totalLeftDerived_underPushout_of_trivialCofibration
    {X Y : C} (x : X ⟶ Y) [Cofibration x] [WeakEquivalence x] :
    (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsEquivalence := by
  apply isEquivalence_totalLeftDerived_underPushout_of_derived_unit x
  apply isIso_derived_unit_of_cofibrant x
  intro Z hZ
  rw [isCofibrant_under_iff] at hZ
  let _ : Cofibration Z.hom := hZ
  rw [weakEquivalences_under_iff, Under.mapPushoutAdj_unit_app]
  -- The underlying map is the chosen pushout of `x` along the cofibration `Z.hom`.
  change WeakEquivalence (pushout.inl Z.hom x)
  infer_instance

/-- The total left- and right-derived functors of a Quillen adjunction are equivalences
simultaneously. -/
lemma isEquivalence_totalLeftDerived_underPushout_iff_right {X Y : C} (x : X ⟶ Y) :
    (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsEquivalence ↔ (underRightDerivedMap x).IsEquivalence := by
  constructor
  · intro h
    let _ : (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsEquivalence := h
    exact (Quillen.derived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).isEquivalence_right_of_isEquivalence_left
  · intro h
    let _ : (Quillen.totalRightDerived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).IsEquivalence := h
    exact (Quillen.derived (underLocalization X) (underLocalization Y)
      (Under.mapPushoutAdj x)).isEquivalence_left_of_isEquivalence_right

/-- Right-derived precomposition respects composition, up to natural isomorphism. -/
noncomputable def underRightDerivedMapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    underRightDerivedMap (f ≫ g) ≅ underRightDerivedMap g ⋙ underRightDerivedMap f := by
  let αf := Quillen.totalRightDerivedUnit (underLocalization X) (underLocalization Y)
    (Under.mapPushoutAdj f)
  let αg := Quillen.totalRightDerivedUnit (underLocalization Y) (underLocalization Z)
    (Under.mapPushoutAdj g)
  let αfg := Quillen.totalRightDerivedUnit (underLocalization X) (underLocalization Z)
    (Under.mapPushoutAdj (f ≫ g))
  let _ : (Quillen.totalRightDerived (underLocalization X) (underLocalization Z)
      (Under.mapPushoutAdj (f ≫ g))).IsRightDerivedFunctor αfg
      (weakEquivalences (Under Z)) :=
    Quillen.isRightDerivedFunctor_totalRightDerived (underLocalization X)
      (underLocalization Z) (Under.mapPushoutAdj (f ≫ g))
  let _ : IsIso αf := isIso_totalRightDerivedUnit_mapPushoutAdj f
  let _ : IsIso αg := isIso_totalRightDerivedUnit_mapPushoutAdj g
  let _ : IsIso αfg := isIso_totalRightDerivedUnit_mapPushoutAdj (f ≫ g)
  let τ := Functor.natTransOfIsRightDerivedFunctorComp
    (eqToIso (Under.mapComp_eq f g).symm) (underLocalization Z) (underLocalization Y)
    (underLocalization X) (weakEquivalences (Under Z)) αg αf αfg
  let _ : (underLocalization Z).EssSurj := Localization.essSurj (underLocalization Z)
    (weakEquivalences (Under Z))
  have hτ : ∀ A, IsIso (τ.app A) := fun A => by
    apply (NatTrans.isIso_app_iff_of_iso τ ((underLocalization Z).objObjPreimageIso A)).1
    exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
      (eqToIso (Under.mapComp_eq f g).symm) (underLocalization Z) (underLocalization Y)
      (underLocalization X) (weakEquivalences (Under Z)) αg αf αfg
      ((underLocalization Z).objPreimage A)
  refine NatIso.ofComponents (fun A => @asIso _ _ _ _ (τ.app A) (hτ A)) ?_
  intro A B h
  exact τ.naturality h

private def derivedEquivalencesUnder : MorphismProperty C := fun _ _ x =>
  (Quillen.totalLeftDerived (underLocalization _) (underLocalization _)
    (Under.pushout x)).IsEquivalence

private instance : derivedEquivalencesUnder.ContainsIdentities (C := C) where
  id_mem X := isEquivalence_totalLeftDerived_underPushout_of_trivialCofibration (𝟙 X)

private instance : derivedEquivalencesUnder.HasTwoOutOfThreeProperty (C := C) where
  comp_mem f g hf hg := by
    let _ : (underRightDerivedMap f).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right f).1 hf
    let _ : (underRightDerivedMap g).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right g).1 hg
    apply (isEquivalence_totalLeftDerived_underPushout_iff_right (f ≫ g)).2
    exact Functor.isEquivalence_of_iso (underRightDerivedMapComp f g).symm
  of_postcomp f g hg hfg := by
    let _ : (underRightDerivedMap g).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right g).1 hg
    let _ : (underRightDerivedMap (f ≫ g)).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right (f ≫ g)).1 hfg
    let _ : (underRightDerivedMap g ⋙ underRightDerivedMap f).IsEquivalence :=
      Functor.isEquivalence_of_iso (underRightDerivedMapComp f g)
    apply (isEquivalence_totalLeftDerived_underPushout_iff_right f).2
    exact Functor.isEquivalence_of_comp_left (underRightDerivedMap g) (underRightDerivedMap f)
  of_precomp f g hf hfg := by
    let _ : (underRightDerivedMap f).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right f).1 hf
    let _ : (underRightDerivedMap (f ≫ g)).IsEquivalence :=
      (isEquivalence_totalLeftDerived_underPushout_iff_right (f ≫ g)).1 hfg
    let _ : (underRightDerivedMap g ⋙ underRightDerivedMap f).IsEquivalence :=
      Functor.isEquivalence_of_iso (underRightDerivedMapComp f g)
    apply (isEquivalence_totalLeftDerived_underPushout_iff_right g).2
    exact Functor.isEquivalence_of_comp_right (underRightDerivedMap g) (underRightDerivedMap f)

/-- Pushout of a weak equivalence between cofibrant objects induces an equivalence of localized
under-categories. -/
lemma isEquivalence_totalLeftDerived_underPushout_of_weakEquivalence
    {X Y : C} (x : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence x] :
    (Quillen.totalLeftDerived (underLocalization X) (underLocalization Y)
      (Under.pushout x)).IsEquivalence := by
  apply map_mem_of_weakEquivalence_of_isCofibrant (𝟭 C) derivedEquivalencesUnder ?_ x
  intro A B f _ _ hf hwe
  let _ : Cofibration f := hf
  let _ : WeakEquivalence f := hwe
  exact isEquivalence_totalLeftDerived_underPushout_of_trivialCofibration f

end HomotopicalAlgebra
