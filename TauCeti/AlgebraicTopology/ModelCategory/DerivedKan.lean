/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunction
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.CategoryTheory.Localization.HomotopyKanExtensions
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# Derived Kan extensions and resolutions

A Quillen adjunction has derived adjunctions to the localized functor induced by either of its
ordinary adjoints. These adjunctions detect homotopy Kan extensions by cofibrant or fibrant
replacement. The one-resolution, every-resolution, and some-resolution criteria are equivalent,
and the standard resolutions give explicit comparison isomorphisms and exhibited Kan extensions.

The arguments are the left and right derived forms of Cisinski's treatment of derived adjunctions
and homotopy (co)limits.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.14,
  Definition 2.3.20 and Example 2.3.21.
* J. Lurie, *Higher topos theory*, text after Proposition A.2.8.7 and Remark A.2.8.8.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

open CategoryTheory.Limits CategoryTheory.Localization

namespace Quillen

universe vA uA vB uB vHA uHA vHB uHB

variable {A : Type uA} [Category.{vA} A] [ModelCategory A]
  {B : Type uB} [Category.{vB} B] [ModelCategory B]
  {HA : Type uHA} [Category.{vHA} HA] {HB : Type uHB} [Category.{vHB} HB]
  (LA : A ⥤ HA) [LA.IsLocalization (weakEquivalences A)]
  (LB : B ⥤ HB) [LB.IsLocalization (weakEquivalences B)]

section Left

variable (Φ : LocalizerMorphism (weakEquivalences B) (weakEquivalences A))
  {K : A ⥤ B} (adj : K ⊣ Φ.functor) [adj.IsQuillen]

private lemma localizedRightDerived :
    (Φ.localizedFunctor LB LA).IsRightDerivedFunctor
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom (weakEquivalences B) :=
  Functor.isRightDerivedFunctor_of_inverts (weakEquivalences B) _
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).symm

private lemma localizedRightDerivedComp [IsLeftQuillen K] [IsRightQuillen Φ.functor] :
    ((Φ.localizedFunctor LB LA) ⋙ totalLeftDerived LA LB K).IsRightDerivedFunctor
      (Functor.whiskerRight
          (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom
          (totalLeftDerived LA LB K) ≫
        (Functor.associator LB (Φ.localizedFunctor LB LA) (totalLeftDerived LA LB K)).hom)
      (weakEquivalences B) := by
  let _ : (Φ.localizedFunctor LB LA).IsRightDerivedFunctor
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom (weakEquivalences B) :=
    localizedRightDerived LA LB Φ
  exact isRightDerivedFunctor_comp_of_isRightQuillen Φ.functor LB LA
    (Φ.localizedFunctor LB LA)
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom
    (totalLeftDerived LA LB K)

private lemma totalLeftDerivedCompLocalizedRight [IsLeftQuillen K] :
    ((totalLeftDerived LA LB K) ⋙ Φ.localizedFunctor LB LA).IsLeftDerivedFunctor
      ((Functor.associator LA (totalLeftDerived LA LB K)
        (Φ.localizedFunctor LB LA)).inv ≫
        Functor.whiskerRight (totalLeftDerivedCounit LA LB K)
          (Φ.localizedFunctor LB LA)) (weakEquivalences A) := by
  let _ : (totalLeftDerived LA LB K).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LA LB K) (weakEquivalences A) :=
    isLeftDerivedFunctor_totalLeftDerived LA LB K
  exact isLeftDerivedFunctor_comp_of_isLeftQuillen K LA LB (totalLeftDerived LA LB K)
    (totalLeftDerivedCounit LA LB K) (Φ.localizedFunctor LB LA)

omit [adj.IsQuillen] in
/-- The derived left adjoint is adjoint to the localized ordinary right adjoint. -/
noncomputable def derivedLeftAdjunction (adj : K ⊣ Φ.functor)
    [IsLeftQuillen K] [IsRightQuillen Φ.functor] :
    totalLeftDerived LA LB K ⊣ Φ.localizedFunctor LB LA := by
  let _ : (totalLeftDerived LA LB K).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LA LB K) (weakEquivalences A) :=
    isLeftDerivedFunctor_totalLeftDerived LA LB K
  let _ : (Φ.localizedFunctor LB LA).IsRightDerivedFunctor
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom (weakEquivalences B) :=
    localizedRightDerived LA LB Φ
  let _ : ((Φ.localizedFunctor LB LA) ⋙ totalLeftDerived LA LB K).IsRightDerivedFunctor
      (Functor.whiskerRight
          (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom
          (totalLeftDerived LA LB K) ≫
        (Functor.associator LB (Φ.localizedFunctor LB LA) (totalLeftDerived LA LB K)).hom)
      (weakEquivalences B) := localizedRightDerivedComp LA LB Φ
  let _ : ((totalLeftDerived LA LB K) ⋙ Φ.localizedFunctor LB LA).IsLeftDerivedFunctor
      ((Functor.associator LA (totalLeftDerived LA LB K)
        (Φ.localizedFunctor LB LA)).inv ≫
        Functor.whiskerRight (totalLeftDerivedCounit LA LB K)
          (Φ.localizedFunctor LB LA)) (weakEquivalences A) :=
    totalLeftDerivedCompLocalizedRight LA LB Φ
  exact adj.derived (weakEquivalences A) (weakEquivalences B) (totalLeftDerivedCounit LA LB K)
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom

omit [adj.IsQuillen] in
/-- The unit of the derived left adjunction is compatible with the ordinary unit. -/
theorem derivedLeftAdjunction_unit_compatibility [IsLeftQuillen K]
    [IsRightQuillen Φ.functor] (F : A) :
    (derivedLeftAdjunction LA LB Φ adj).unit.app (LA.obj F) ≫
        (Φ.localizedFunctor LB LA).map ((totalLeftDerivedCounit LA LB K).app F) =
      LA.map (adj.unit.app F) ≫
        (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app (K.obj F) := by
  let _ : (totalLeftDerived LA LB K).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LA LB K) (weakEquivalences A) :=
    isLeftDerivedFunctor_totalLeftDerived LA LB K
  let _ : (Φ.localizedFunctor LB LA).IsRightDerivedFunctor
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom (weakEquivalences B) :=
    localizedRightDerived LA LB Φ
  let _ : ((Φ.localizedFunctor LB LA) ⋙ totalLeftDerived LA LB K).IsRightDerivedFunctor
      (Functor.whiskerRight
          (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom
          (totalLeftDerived LA LB K) ≫
        (Functor.associator LB (Φ.localizedFunctor LB LA) (totalLeftDerived LA LB K)).hom)
      (weakEquivalences B) := localizedRightDerivedComp LA LB Φ
  let _ : ((totalLeftDerived LA LB K) ⋙ Φ.localizedFunctor LB LA).IsLeftDerivedFunctor
      ((Functor.associator LA (totalLeftDerived LA LB K)
        (Φ.localizedFunctor LB LA)).inv ≫
        Functor.whiskerRight (totalLeftDerivedCounit LA LB K)
          (Φ.localizedFunctor LB LA)) (weakEquivalences A) :=
    totalLeftDerivedCompLocalizedRight LA LB Φ
  exact adj.derivedη_fac_app (weakEquivalences A)
    (totalLeftDerivedCounit LA LB K)
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom F

/-- A candidate is a homotopy left Kan extension exactly when one cofibrant replacement has
weak-equivalent induced map. -/
theorem isHomotopyLeftKanExtension_iff_weakEquivalence
    {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) {F' : A} (τ : F' ⟶ F)
    (hτ : WeakEquivalence τ) (hF' : IsCofibrant F') :
    IsHomotopyLeftKanExtension Φ LB LA η ↔
      WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η) := by
  let _ : IsLeftQuillen K := Adjunction.IsQuillen.isLeftQuillen adj
  let _ : IsRightQuillen Φ.functor := adj.isRightQuillen
  let _ : WeakEquivalence τ := hτ
  let _ : IsIso (LA.map τ) :=
    Localization.inverts LA (weakEquivalences A) τ (mem_weakEquivalences τ)
  let _ : IsIso ((totalLeftDerived LA LB K).map (LA.map τ)) := inferInstance
  let _ : IsIso ((totalLeftDerivedCounit LA LB K).app F') :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant K LA LB (totalLeftDerived LA LB K)
      (totalLeftDerivedCounit LA LB K)).1 (isLeftDerivedFunctor_totalLeftDerived LA LB K) F' hF'
  let _ : (totalLeftDerived LA LB K).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LA LB K) (weakEquivalences A) :=
    isLeftDerivedFunctor_totalLeftDerived LA LB K
  calc
    IsHomotopyLeftKanExtension Φ LB LA η ↔
        IsIso (derivedLeftKanComparison Φ LB LA adj (totalLeftDerivedCounit LA LB K) η) :=
      isHomotopyLeftKanExtension_iff_isIso_derivedLeftKanComparison Φ LB LA adj
        (totalLeftDerivedCounit LA LB K) (derivedLeftAdjunction LA LB Φ adj)
        (derivedLeftAdjunction_unit_compatibility LA LB Φ adj) η
    _ ↔ IsIso (derivedLeftKanComparison Φ LB LA adj (totalLeftDerivedCounit LA LB K)
        (τ ≫ η)) := by
      rw [← derivedLeftKanComparison_precompose, isIso_comp_left_iff]
    _ ↔ IsIso (LB.map (K.map τ ≫ (adj.homEquiv F G).symm η)) := by
      rw [derivedLeftKanComparison_eq, isIso_comp_left_iff,
        adj.homEquiv_naturality_left_symm]
    _ ↔ WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η) :=
      (weakEquivalence_iff_isIso_map LB _).symm

/-- The standard cofibrant resolution computes an exhibited homotopy left Kan extension. -/
theorem weakEquivalence_leftKan_cofibrant_resolution {F : A} {G : B}
    (η : F ⟶ Φ.functor.obj G) (h : IsHomotopyLeftKanExtension Φ LB LA η) :
    WeakEquivalence (K.map (CofibrantObject.HoCat.pResolutionObj F) ≫
      (adj.homEquiv F G).symm η) :=
  (isHomotopyLeftKanExtension_iff_weakEquivalence LA LB Φ adj η
    (CofibrantObject.HoCat.pResolutionObj F) inferInstance inferInstance).1 h

/-- Every cofibrant resolution detects homotopy left Kan extensions. -/
theorem isHomotopyLeftKanExtension_iff_forall_cofibrant_resolution
    {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB LA η ↔
      ∀ {F' : A} (τ : F' ⟶ F), IsCofibrant F' → WeakEquivalence τ →
        WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyLeftKanExtension_iff_weakEquivalence LA LB Φ adj η τ hτ hF').1 h
  · intro h
    apply (isHomotopyLeftKanExtension_iff_weakEquivalence LA LB Φ adj η
      (CofibrantObject.HoCat.pResolutionObj F) inferInstance inferInstance).2
    exact h _ inferInstance inferInstance

/-- Some cofibrant resolution detects homotopy left Kan extensions. -/
theorem isHomotopyLeftKanExtension_iff_exists_cofibrant_resolution
    {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB LA η ↔
      ∃ (F' : A) (τ : F' ⟶ F), IsCofibrant F' ∧ WeakEquivalence τ ∧
        WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η) := by
  constructor
  · intro h
    exact ⟨CofibrantObject.HoCat.resolutionObj F, CofibrantObject.HoCat.pResolutionObj F,
      inferInstance, inferInstance, weakEquivalence_leftKan_cofibrant_resolution LA LB Φ adj η h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyLeftKanExtension_iff_weakEquivalence LA LB Φ adj η τ hτ hF').2 hq

include LA LB in
/-- The some-resolution and every-resolution left Kan criteria are equivalent. -/
theorem exists_leftKan_cofibrant_resolution_iff_forall
    {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    (∃ (F' : A) (τ : F' ⟶ F), IsCofibrant F' ∧ WeakEquivalence τ ∧
      WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η)) ↔
        ∀ {F' : A} (τ : F' ⟶ F), IsCofibrant F' → WeakEquivalence τ →
          WeakEquivalence (K.map τ ≫ (adj.homEquiv F G).symm η) :=
  (isHomotopyLeftKanExtension_iff_exists_cofibrant_resolution LA LB Φ adj η).symm.trans
    (isHomotopyLeftKanExtension_iff_forall_cofibrant_resolution LA LB Φ adj η)

/-- The standard cofibrant resolution computes the left derived Kan extension. -/
noncomputable def derivedLeftKanResolutionIso [IsLeftQuillen K] (F : A) :
    (totalLeftDerived LA LB K).obj (LA.obj F) ≅
      LB.obj (K.obj (CofibrantObject.HoCat.resolutionObj F)) := by
  let _ : IsIso ((totalLeftDerivedCounit LA LB K).app
      (CofibrantObject.HoCat.resolutionObj F)) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant K LA LB (totalLeftDerived LA LB K)
      (totalLeftDerivedCounit LA LB K)).1 (isLeftDerivedFunctor_totalLeftDerived LA LB K) _
      inferInstance
  exact (totalLeftDerived LA LB K).mapIso
      (Localization.isoOfHom LA (weakEquivalences A) (CofibrantObject.HoCat.pResolutionObj F)
        (mem_weakEquivalences _)).symm ≪≫
    asIso ((totalLeftDerivedCounit LA LB K).app (CofibrantObject.HoCat.resolutionObj F))

/-- The forward standard-resolution comparison for a left derived Kan extension. -/
lemma derivedLeftKanResolutionIso_hom [IsLeftQuillen K] (F : A) :
    (derivedLeftKanResolutionIso LA LB F).hom =
      (totalLeftDerived LA LB K).map ((Localization.isoOfHom LA (weakEquivalences A)
        (CofibrantObject.HoCat.pResolutionObj F) (mem_weakEquivalences _)).inv) ≫
        (totalLeftDerivedCounit LA LB K).app (CofibrantObject.HoCat.resolutionObj F) := by
  simp only [derivedLeftKanResolutionIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom]

/-- The unit of the ordinary adjunction exhibits a homotopy left Kan extension of a cofibrant
object. -/
theorem isHomotopyLeftKanExtension_unit_of_isCofibrant {F : A} (hF : IsCofibrant F) :
    IsHomotopyLeftKanExtension Φ LB LA (adj.unit.app F) := by
  apply (isHomotopyLeftKanExtension_iff_weakEquivalence LA LB Φ adj (adj.unit.app F)
    (𝟙 F) inferInstance hF).2
  have hq : (adj.homEquiv F (K.obj F)).symm (adj.unit.app F) = 𝟙 (K.obj F) :=
    adj.homEquiv_symm_unit F
  simp only [Functor.id_obj]
  rw [hq, Category.comp_id, CategoryTheory.Functor.map_id]
  infer_instance


end Left

section Right

variable (Φ : LocalizerMorphism (weakEquivalences A) (weakEquivalences B))
  {K : B ⥤ A} (adj : Φ.functor ⊣ K) [adj.IsQuillen]

private lemma localizedLeftDerived :
    (Φ.localizedFunctor LA LB).IsLeftDerivedFunctor
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv (weakEquivalences A) :=
  Functor.isLeftDerivedFunctor_of_inverts (weakEquivalences A) _
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).symm

omit [adj.IsQuillen] in
private lemma localizedLeftDerivedComp [IsLeftQuillen Φ.functor] :
    ((Φ.localizedFunctor LA LB) ⋙ totalRightDerived LA LB adj).IsLeftDerivedFunctor
      ((Functor.associator LA (Φ.localizedFunctor LA LB) (totalRightDerived LA LB adj)).inv ≫
        Functor.whiskerRight
          (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
          (totalRightDerived LA LB adj)) (weakEquivalences A) := by
  let _ : (Φ.localizedFunctor LA LB).IsLeftDerivedFunctor
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv (weakEquivalences A) :=
    localizedLeftDerived LA LB Φ
  exact isLeftDerivedFunctor_comp_of_isLeftQuillen Φ.functor LA LB
    (Φ.localizedFunctor LA LB)
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
    (totalRightDerived LA LB adj)

omit [adj.IsQuillen] in
private lemma totalRightDerivedCompLocalizedLeft [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] :
    ((totalRightDerived LA LB adj) ⋙ Φ.localizedFunctor LA LB).IsRightDerivedFunctor
      (Functor.whiskerRight (totalRightDerivedUnit LA LB adj)
          (Φ.localizedFunctor LA LB) ≫
        (Functor.associator LB (totalRightDerived LA LB adj)
          (Φ.localizedFunctor LA LB)).hom) (weakEquivalences B) := by
  let _ : (totalRightDerived LA LB adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LA LB adj) (weakEquivalences B) :=
    isRightDerivedFunctor_totalRightDerived LA LB adj
  exact isRightDerivedFunctor_comp_of_isRightQuillen K LB LA (totalRightDerived LA LB adj)
    (totalRightDerivedUnit LA LB adj) (Φ.localizedFunctor LA LB)

omit [adj.IsQuillen] in
/-- The localized ordinary left adjoint is adjoint to the derived right adjoint. -/
noncomputable def derivedRightAdjunction [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] :
    Φ.localizedFunctor LA LB ⊣ totalRightDerived LA LB adj := by
  let _ : (totalRightDerived LA LB adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LA LB adj) (weakEquivalences B) :=
    isRightDerivedFunctor_totalRightDerived LA LB adj
  let _ : (Φ.localizedFunctor LA LB).IsLeftDerivedFunctor
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv (weakEquivalences A) :=
    localizedLeftDerived LA LB Φ
  let _ : ((Φ.localizedFunctor LA LB) ⋙ totalRightDerived LA LB adj).IsLeftDerivedFunctor
      ((Functor.associator LA (Φ.localizedFunctor LA LB) (totalRightDerived LA LB adj)).inv ≫
        Functor.whiskerRight
          (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
          (totalRightDerived LA LB adj)) (weakEquivalences A) :=
    localizedLeftDerivedComp LA LB Φ adj
  let _ : ((totalRightDerived LA LB adj) ⋙ Φ.localizedFunctor LA LB).IsRightDerivedFunctor
      (Functor.whiskerRight (totalRightDerivedUnit LA LB adj)
          (Φ.localizedFunctor LA LB) ≫
        (Functor.associator LB (totalRightDerived LA LB adj)
          (Φ.localizedFunctor LA LB)).hom) (weakEquivalences B) :=
    totalRightDerivedCompLocalizedLeft LA LB Φ adj
  exact adj.derived (weakEquivalences A) (weakEquivalences B)
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
    (totalRightDerivedUnit LA LB adj)

omit [adj.IsQuillen] in
/-- The counit of the derived right adjunction is compatible with the ordinary counit. -/
theorem derivedRightAdjunction_counit_compatibility [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] (F : B) :
    (Φ.localizedFunctor LA LB).map ((totalRightDerivedUnit LA LB adj).app F) ≫
        (derivedRightAdjunction LA LB Φ adj).counit.app (LB.obj F) =
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app (K.obj F) ≫
        LB.map (adj.counit.app F) := by
  let _ : (totalRightDerived LA LB adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LA LB adj) (weakEquivalences B) :=
    isRightDerivedFunctor_totalRightDerived LA LB adj
  let _ : (Φ.localizedFunctor LA LB).IsLeftDerivedFunctor
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv (weakEquivalences A) :=
    localizedLeftDerived LA LB Φ
  let _ : ((Φ.localizedFunctor LA LB) ⋙ totalRightDerived LA LB adj).IsLeftDerivedFunctor
      ((Functor.associator LA (Φ.localizedFunctor LA LB) (totalRightDerived LA LB adj)).inv ≫
        Functor.whiskerRight
          (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
          (totalRightDerived LA LB adj)) (weakEquivalences A) :=
    localizedLeftDerivedComp LA LB Φ adj
  let _ : ((totalRightDerived LA LB adj) ⋙ Φ.localizedFunctor LA LB).IsRightDerivedFunctor
      (Functor.whiskerRight (totalRightDerivedUnit LA LB adj)
          (Φ.localizedFunctor LA LB) ≫
        (Functor.associator LB (totalRightDerived LA LB adj)
          (Φ.localizedFunctor LA LB)).hom) (weakEquivalences B) :=
    totalRightDerivedCompLocalizedLeft LA LB Φ adj
  exact adj.derivedε_fac_app (weakEquivalences B)
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv
    (totalRightDerivedUnit LA LB adj) F

/-- A candidate is a homotopy right Kan extension exactly when one fibrant replacement has
weak-equivalent induced map. -/
theorem isHomotopyRightKanExtension_iff_weakEquivalence
    {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) {F' : B} (τ : F ⟶ F')
    (hτ : WeakEquivalence τ) (hF' : IsFibrant F') :
    IsHomotopyRightKanExtension Φ LA LB η ↔
      WeakEquivalence (adj.homEquiv G F η ≫ K.map τ) := by
  let _ : IsLeftQuillen Φ.functor := Adjunction.IsQuillen.isLeftQuillen adj
  let _ : IsRightQuillen K := adj.isRightQuillen
  let _ : WeakEquivalence τ := hτ
  let _ : IsIso (LB.map τ) :=
    Localization.inverts LB (weakEquivalences B) τ (mem_weakEquivalences τ)
  let _ : IsIso ((totalRightDerived LA LB adj).map (LB.map τ)) := inferInstance
  let _ : IsIso ((totalRightDerivedUnit LA LB adj).app F') :=
    (isRightDerivedFunctor_iff_isIso_app_of_isFibrant K LB LA (totalRightDerived LA LB adj)
      (totalRightDerivedUnit LA LB adj)).1 (isRightDerivedFunctor_totalRightDerived LA LB adj)
      F' hF'
  let _ : (totalRightDerived LA LB adj).IsRightDerivedFunctor
      (totalRightDerivedUnit LA LB adj) (weakEquivalences B) :=
    isRightDerivedFunctor_totalRightDerived LA LB adj
  calc
    IsHomotopyRightKanExtension Φ LA LB η ↔
        IsIso (derivedRightKanComparison Φ LA LB adj (totalRightDerivedUnit LA LB adj) η) :=
      isHomotopyRightKanExtension_iff_isIso_derivedRightKanComparison Φ LA LB adj
        (totalRightDerivedUnit LA LB adj) (derivedRightAdjunction LA LB Φ adj)
        (derivedRightAdjunction_counit_compatibility LA LB Φ adj) η
    _ ↔ IsIso (derivedRightKanComparison Φ LA LB adj (totalRightDerivedUnit LA LB adj) η ≫
        (totalRightDerived LA LB adj).map (LB.map τ)) := by
      rw [isIso_comp_right_iff]
    _ ↔ IsIso (LA.map (adj.homEquiv G F η ≫ K.map τ)) := by
      rw [derivedRightKanComparison_postcompose, derivedRightKanComparison_eq,
        isIso_comp_right_iff, adj.homEquiv_naturality_right]
    _ ↔ WeakEquivalence (adj.homEquiv G F η ≫ K.map τ) :=
      (weakEquivalence_iff_isIso_map LA _).symm

/-- The standard fibrant resolution computes an exhibited homotopy right Kan extension. -/
theorem weakEquivalence_rightKan_fibrant_resolution {G : A} {F : B}
    (η : Φ.functor.obj G ⟶ F) (h : IsHomotopyRightKanExtension Φ LA LB η) :
    WeakEquivalence (adj.homEquiv G F η ≫
      K.map (FibrantObject.HoCat.iResolutionObj F)) :=
  (isHomotopyRightKanExtension_iff_weakEquivalence LA LB Φ adj η
    (FibrantObject.HoCat.iResolutionObj F) inferInstance inferInstance).1 h

/-- Every fibrant resolution detects homotopy right Kan extensions. -/
theorem isHomotopyRightKanExtension_iff_forall_fibrant_resolution
    {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension Φ LA LB η ↔
      ∀ {F' : B} (τ : F ⟶ F'), IsFibrant F' → WeakEquivalence τ →
        WeakEquivalence (adj.homEquiv G F η ≫ K.map τ) := by
  constructor
  · intro h F' τ hF' hτ
    exact (isHomotopyRightKanExtension_iff_weakEquivalence LA LB Φ adj η τ hτ hF').1 h
  · intro h
    apply (isHomotopyRightKanExtension_iff_weakEquivalence LA LB Φ adj η
      (FibrantObject.HoCat.iResolutionObj F) inferInstance inferInstance).2
    exact h _ inferInstance inferInstance

/-- Some fibrant resolution detects homotopy right Kan extensions. -/
theorem isHomotopyRightKanExtension_iff_exists_fibrant_resolution
    {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension Φ LA LB η ↔
      ∃ (F' : B) (τ : F ⟶ F'), IsFibrant F' ∧ WeakEquivalence τ ∧
        WeakEquivalence (adj.homEquiv G F η ≫ K.map τ) := by
  constructor
  · intro h
    exact ⟨FibrantObject.HoCat.resolutionObj F, FibrantObject.HoCat.iResolutionObj F,
      inferInstance, inferInstance, weakEquivalence_rightKan_fibrant_resolution LA LB Φ adj η h⟩
  · rintro ⟨F', τ, hF', hτ, hq⟩
    exact (isHomotopyRightKanExtension_iff_weakEquivalence LA LB Φ adj η τ hτ hF').2 hq

include LA LB in
/-- The some-resolution and every-resolution right Kan criteria are equivalent. -/
theorem exists_rightKan_fibrant_resolution_iff_forall
    {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    (∃ (F' : B) (τ : F ⟶ F'), IsFibrant F' ∧ WeakEquivalence τ ∧
      WeakEquivalence (adj.homEquiv G F η ≫ K.map τ)) ↔
        ∀ {F' : B} (τ : F ⟶ F'), IsFibrant F' → WeakEquivalence τ →
          WeakEquivalence (adj.homEquiv G F η ≫ K.map τ) :=
  (isHomotopyRightKanExtension_iff_exists_fibrant_resolution LA LB Φ adj η).symm.trans
    (isHomotopyRightKanExtension_iff_forall_fibrant_resolution LA LB Φ adj η)

/-- The derived unit is invertible at the standard fibrant resolution. -/
local instance isIso_totalRightDerivedUnit_resolution [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] (F : B) :
    IsIso ((totalRightDerivedUnit LA LB adj).app
      (FibrantObject.HoCat.resolutionObj F)) := by
  exact (isRightDerivedFunctor_iff_isIso_app_of_isFibrant K LB LA
    (totalRightDerived LA LB adj) (totalRightDerivedUnit LA LB adj)).1
    (isRightDerivedFunctor_totalRightDerived LA LB adj) _ inferInstance

/-- The standard fibrant resolution computes the right derived Kan extension. -/
noncomputable def derivedRightKanResolutionIso [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] (F : B) :
    (totalRightDerived LA LB adj).obj (LB.obj F) ≅
      LA.obj (K.obj (FibrantObject.HoCat.resolutionObj F)) := by
  let _ : IsIso (LB.map (FibrantObject.HoCat.iResolutionObj F)) :=
    Localization.inverts LB (weakEquivalences B) _ (mem_weakEquivalences _)
  exact (totalRightDerived LA LB adj).mapIso
      (asIso (LB.map (FibrantObject.HoCat.iResolutionObj F))) ≪≫
    (asIso ((totalRightDerivedUnit LA LB adj).app
      (FibrantObject.HoCat.resolutionObj F))).symm

omit [adj.IsQuillen] in
/-- The forward standard-resolution comparison for a right derived Kan extension. -/
lemma derivedRightKanResolutionIso_hom [IsLeftQuillen Φ.functor]
    [IsRightQuillen K] (F : B) :
    (derivedRightKanResolutionIso LA LB Φ adj F).hom =
      (totalRightDerived LA LB adj).map (LB.map (FibrantObject.HoCat.iResolutionObj F)) ≫
        CategoryTheory.inv ((totalRightDerivedUnit LA LB adj).app
          (FibrantObject.HoCat.resolutionObj F)) := by
  simp only [derivedRightKanResolutionIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Iso.symm_hom, asIso_inv]

/-- The counit of the ordinary adjunction exhibits a homotopy right Kan extension of a fibrant
object. -/
theorem isHomotopyRightKanExtension_counit_of_isFibrant {F : B} (hF : IsFibrant F) :
    IsHomotopyRightKanExtension Φ LA LB (adj.counit.app F) := by
  apply (isHomotopyRightKanExtension_iff_weakEquivalence LA LB Φ adj (adj.counit.app F)
    (𝟙 F) ((weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)) hF).2
  have hq : adj.homEquiv (K.obj F) F (adj.counit.app F) = 𝟙 (K.obj F) := by
    apply (adj.homEquiv _ _).symm.injective
    exact (Equiv.symm_apply_apply _ _).trans (adj.homEquiv_symm_id F).symm
  simp only [Functor.id_obj]
  rw [hq, Category.id_comp, CategoryTheory.Functor.map_id]
  infer_instance


end Right

end Quillen

end HomotopicalAlgebra
