/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedComposition
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Left Quillen functors preserve homotopy colimits

We compare the two derived compositions of diagram postcomposition and colimits. The resulting
natural isomorphism transports invertibility of derived-colimit comparisons. A resolution is used
only to extend the derived counit of postcomposition to levelwise-cofibrant diagrams, not to form
the comparison square. This proves ModelCategories §3.1.5.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory.Limits CategoryTheory.Localization

namespace Quillen

universe vJ uJ vC uC vC' uC' vD uD vD' uD' vDJ uDJ vDJ' uDJ'

/-- A left Quillen functor which preserves the initial object preserves cofibrant objects. -/
lemma isCofibrant_obj_of_preservesInitial
    {C : Type uC} [Category.{vC} C] [ModelCategory C]
    {C' : Type uC'} [Category.{vC'} C'] [ModelCategory C']
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    {X : C} (hX : IsCofibrant X) : IsCofibrant (Φ.obj X) := by
  rw [isCofibrant_iff] at hX
  let _ : Cofibration (initial.to X) := hX
  rw [isCofibrant_iff_of_isInitial (Φ.map (initial.to X))
    (initialIsInitial.isInitialObj Φ (⊥_ C))]
  infer_instance

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {C' : Type uC'} [Category.{vC'} C'] [ModelCategory C']
  [HasColimitsOfShape J C] [HasColimitsOfShape J C']
  [ModelCategory (J ⥤ C)] [ModelCategory (J ⥤ C')]
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {DJ : Type uDJ} [Category.{vDJ} DJ] {DJ' : Type uDJ'} [Category.{vDJ'} DJ']
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (L' : C' ⥤ D') [L'.IsLocalization (weakEquivalences C')]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]
  (LJ' : (J ⥤ C') ⥤ DJ') [LJ'.IsLocalization ((weakEquivalences C').functorCategory J)]

/-- For a Quillen colimit-constant adjunction, colimits preserve cofibrant objects. -/
lemma isCofibrant_colimit [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsCofibrant F) : IsCofibrant (colimit F) := by
  let _ := (colimConstAdj (J := J) (C := C)).leftAdjoint_preservesColimits
  let _ : IsLeftQuillen (colim : (J ⥤ C) ⥤ C) :=
    (colimConstAdj (J := J) (C := C)).isLeftQuillen
  exact isCofibrant_obj_of_preservesInitial (colim : (J ⥤ C) ⥤ C) hF

omit [HasColimitsOfShape J C] [HasColimitsOfShape J C'] in
omit [ModelCategory C'] in
/-- Left-Quillen postcomposition preserves cofibrant diagrams when the underlying functor
preserves the initial object. -/
lemma isCofibrant_postcomp (Φ : C ⥤ C')
    [PreservesColimit (Functor.empty.{0} C) Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    {F : J ⥤ C} (hF : IsCofibrant F) : IsCofibrant (F ⋙ Φ) := by
  let _ := preservesColimitsOfShape_pempty_of_preservesInitial Φ
  exact isCofibrant_obj_of_preservesInitial
    ((Functor.whiskeringRight J C C').obj Φ) hF

omit [HasColimitsOfShape J C] [HasColimitsOfShape J C'] in
/-- The derived counit of left-Quillen diagram postcomposition is invertible on every levelwise
cofibrant diagram, even if that diagram is not cofibrant for the diagram model structure. -/
lemma isIso_totalLeftDerivedCounit_postcomp_of_levelwise
    (Φ : C ⥤ C') [IsLeftQuillen Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    [LJ.IsLocalization (weakEquivalences (J ⥤ C))]
    [LJ'.IsLocalization (weakEquivalences (J ⥤ C'))]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hCof : ∀ {F : J ⥤ C}, IsCofibrant F → ∀ j, IsCofibrant (F.obj j))
    {F : J ⥤ C} (hF : ∀ j, IsCofibrant (F.obj j)) :
    IsIso ((totalLeftDerivedCounit LJ LJ'
      ((Functor.whiskeringRight J C C').obj Φ)).app F) := by
  let P := (Functor.whiskeringRight J C C').obj Φ
  let F' := CofibrantObject.HoCat.resolutionObj F
  let τ := CofibrantObject.HoCat.pResolutionObj F
  let _ : IsLeftQuillen P := inferInstance
  let _ : IsIso ((totalLeftDerivedCounit LJ LJ' P).app F') :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant P LJ LJ' _ _).1
      (isLeftDerivedFunctor_totalLeftDerived LJ LJ' P) F' inferInstance
  have hτ : ∀ j, weakEquivalences C (τ.app j) := by
    have h := (weakEquivalence_iff τ).1 (inferInstance : WeakEquivalence τ)
    rw [hW] at h
    exact h
  let _ : IsIso (LJ.map τ) := Localization.inverts LJ
    ((weakEquivalences C).functorCategory J) τ hτ
  have hPτ : ∀ j, weakEquivalences C' ((P.map τ).app j) := fun j ↦ by
    let _ : IsCofibrant (F'.obj j) := hCof inferInstance j
    let _ : IsCofibrant (F.obj j) := hF j
    let _ : WeakEquivalence (τ.app j) := (weakEquivalence_iff _).2 (hτ j)
    exact map_mem_of_weakEquivalence_of_isCofibrant Φ (weakEquivalences C')
      (fun {_ _} f _ _ hf hwe ↦ (IsLeftQuillen.map_trivialCofibration Φ f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2) (τ.app j)
  let _ : IsIso (LJ'.map (P.map τ)) := Localization.inverts LJ'
    ((weakEquivalences C').functorCategory J) _ hPτ
  have hnat := (totalLeftDerivedCounit LJ LJ' P).naturality τ
  simp only [Functor.comp_map] at hnat
  rw [← isIso_comp_left_iff ((totalLeftDerived LJ LJ' P).map (LJ.map τ)), hnat]
  infer_instance

omit [HasColimitsOfShape J C'] [ModelCategory (J ⥤ C')] in
/-- The derived colimit followed by the derived left Quillen functor is left derived for the
corresponding composite. -/
lemma derivedColimit_comp_isLeftDerivedFunctor
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [LJ.IsLocalization (weakEquivalences (J ⥤ C))]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen] :
    (derivedColimit L LJ hW ⋙ totalLeftDerived L L' Φ).IsLeftDerivedFunctor
      (leftDerivedCompCounit LJ (colim : (J ⥤ C) ⥤ C) Φ L L'
        (derivedColimit L LJ hW) (totalLeftDerived L L' Φ)
        (derivedColimitCounit L LJ hW) (totalLeftDerivedCounit L L' Φ))
      (weakEquivalences (J ⥤ C)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ : IsLeftQuillen (colim : (J ⥤ C) ⥤ C) :=
    (colimConstAdj (J := J) (C := C)).isLeftQuillen
  let _ : (derivedColimit L LJ hW).IsLeftDerivedFunctor
      (derivedColimitCounit L LJ hW) (weakEquivalences (J ⥤ C)) :=
    isLeftDerivedFunctor_totalLeftDerived LJ L (colim : (J ⥤ C) ⥤ C)
  let _ : (totalLeftDerived L L' Φ).IsLeftDerivedFunctor
      (totalLeftDerivedCounit L L' Φ) (weakEquivalences C) :=
    isLeftDerivedFunctor_totalLeftDerived L L' Φ
  exact isLeftDerivedFunctor_comp_of_preserves (colim : (J ⥤ C) ⥤ C) Φ
    (fun _ hF ↦ isCofibrant_colimit hF)
    (fun {_ _} f _ _ hf hwe ↦ (IsLeftQuillen.map_trivialCofibration _ f
      ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2)
    (fun _ hX ↦ isCofibrant_obj_of_preservesInitial Φ hX)
    (fun {_ _} f _ _ hf hwe ↦ (IsLeftQuillen.map_trivialCofibration Φ f
      ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2)
    LJ L L' _ _ _ _

omit [HasColimitsOfShape J C] in
/-- Derived diagram postcomposition followed by the derived colimit is left derived for the
corresponding composite. -/
lemma postcomp_comp_derivedColimit_isLeftDerivedFunctor
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    [LJ.IsLocalization (weakEquivalences (J ⥤ C))]
    [LJ'.IsLocalization (weakEquivalences (J ⥤ C'))]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ C') = (weakEquivalences C').functorCategory J)
    [(colimConstAdj (J := J) (C := C')).IsQuillen] :
    (totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ) ⋙
      derivedColimit L' LJ' hW').IsLeftDerivedFunctor
      (leftDerivedCompCounit LJ ((Functor.whiskeringRight J C C').obj Φ)
        (colim : (J ⥤ C') ⥤ C') LJ' L'
        (totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
        (derivedColimit L' LJ' hW')
        (totalLeftDerivedCounit LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
        (derivedColimitCounit L' LJ' hW')) (weakEquivalences (J ⥤ C)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ := isLocalization_diagram_of_levelwise LJ' hW'
  let _ : IsLeftQuillen (colim : (J ⥤ C') ⥤ C') :=
    (colimConstAdj (J := J) (C := C')).isLeftQuillen
  let _ : (totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ)).IsLeftDerivedFunctor
      (totalLeftDerivedCounit LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
      (weakEquivalences (J ⥤ C)) := isLeftDerivedFunctor_totalLeftDerived _ _ _
  let _ : (derivedColimit L' LJ' hW').IsLeftDerivedFunctor
      (derivedColimitCounit L' LJ' hW') (weakEquivalences (J ⥤ C')) :=
    isLeftDerivedFunctor_totalLeftDerived LJ' L' (colim : (J ⥤ C') ⥤ C')
  exact isLeftDerivedFunctor_comp_of_preserves
    ((Functor.whiskeringRight J C C').obj Φ) (colim : (J ⥤ C') ⥤ C')
    (fun _ hF ↦ isCofibrant_postcomp Φ hF) (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration _ f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2)
    (fun _ hF ↦ isCofibrant_colimit hF) (fun {_ _} f _ _ hf hwe ↦
      (IsLeftQuillen.map_trivialCofibration _ f
        ((mem_trivialCofibrations_iff f).2 ⟨hf, hwe⟩)).2) LJ LJ' L' _ _ _ _

/-- The canonical natural isomorphism comparing the two derived compositions of colimit,
postcomposition, and the given left Quillen functor. -/
@[expose] noncomputable def derivedColimitPostcompIso
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [PreservesColimitsOfShape J Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    [LJ.IsLocalization (weakEquivalences (J ⥤ C))]
    [LJ'.IsLocalization (weakEquivalences (J ⥤ C'))]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ C') = (weakEquivalences C').functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J) (C := C')).IsQuillen] :
    derivedColimit L LJ hW ⋙ totalLeftDerived L L' Φ ≅
      totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ) ⋙
        derivedColimit L' LJ' hW' := by
  let _ := derivedColimit_comp_isLeftDerivedFunctor L L' LJ Φ hW
  let _ := postcomp_comp_derivedColimit_isLeftDerivedFunctor L' LJ LJ' Φ hW hW'
  exact Functor.leftDerivedNatIso _ _
    (leftDerivedCompCounit LJ (colim : (J ⥤ C) ⥤ C) Φ L L'
      (derivedColimit L LJ hW) (totalLeftDerived L L' Φ)
      (derivedColimitCounit L LJ hW) (totalLeftDerivedCounit L L' Φ))
    (leftDerivedCompCounit LJ ((Functor.whiskeringRight J C C').obj Φ)
      (colim : (J ⥤ C') ⥤ C') LJ' L'
      (totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
      (derivedColimit L' LJ' hW')
      (totalLeftDerivedCounit LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
      (derivedColimitCounit L' LJ' hW')) (weakEquivalences (J ⥤ C))
    (Functor.isoWhiskerRight (preservesColimitNatIso Φ) L')

/-- The derived-composition comparison is compatible with the two composite counits. -/
lemma derivedColimitPostcompIso_hom_app_comp
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [PreservesColimitsOfShape J Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    [LJ.IsLocalization (weakEquivalences (J ⥤ C))]
    [LJ'.IsLocalization (weakEquivalences (J ⥤ C'))]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ C') = (weakEquivalences C').functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J) (C := C')).IsQuillen] (F : J ⥤ C) :
    (derivedColimitPostcompIso L L' LJ LJ' Φ hW hW').hom.app (LJ.obj F) ≫
      (leftDerivedCompCounit LJ ((Functor.whiskeringRight J C C').obj Φ)
        (colim : (J ⥤ C') ⥤ C') LJ' L'
        (totalLeftDerived LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
        (derivedColimit L' LJ' hW')
        (totalLeftDerivedCounit LJ LJ' ((Functor.whiskeringRight J C C').obj Φ))
        (derivedColimitCounit L' LJ' hW')).app F =
      (leftDerivedCompCounit LJ (colim : (J ⥤ C) ⥤ C) Φ L L'
        (derivedColimit L LJ hW) (totalLeftDerived L L' Φ)
        (derivedColimitCounit L LJ hW) (totalLeftDerivedCounit L L' Φ)).app F ≫
        L'.map ((preservesColimitIso Φ F).hom) := by
  let _ := derivedColimit_comp_isLeftDerivedFunctor L L' LJ Φ hW
  let _ := postcomp_comp_derivedColimit_isLeftDerivedFunctor L' LJ LJ' Φ hW hW'
  exact Functor.leftDerivedNatTrans_app _ _ _ _ (weakEquivalences (J ⥤ C))
    (Functor.isoWhiskerRight (preservesColimitNatIso Φ) L').hom F

/-- The preserved-colimit isomorphism identifies the desc of a mapped cocone. -/
lemma preservesColimitIso_hom_comp_mapCocone_desc
    {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
    {F : J ⥤ C} (Φ : C ⥤ C') [HasColimit F] [HasColimit (F ⋙ Φ)]
    [PreservesColimit F Φ] (c : Cocone F) :
    (preservesColimitIso Φ F).hom ≫ colimit.desc (F ⋙ Φ) (Φ.mapCocone c) =
      Φ.map (colimit.desc F c) := by
  rw [← cancel_epi (preservesColimitIso Φ F).inv]
  simp

/-- Left Quillen postcomposition preserves invertibility of the derived-colimit comparison. -/
lemma isIso_derivedColimitComparison_postcomp
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [PreservesColimitsOfShape J Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ C') = (weakEquivalences C').functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J) (C := C')).IsQuillen]
    (hCof : ∀ {G : J ⥤ C}, IsCofibrant G → ∀ j, IsCofibrant (G.obj j))
    {F : J ⥤ C} (c : Cocone F) (hF : ∀ j, IsCofibrant (F.obj j))
    (hX : IsCofibrant c.pt)
    (h : IsIso (derivedColimitComparison L LJ (derivedColimitCounit L LJ hW) c)) :
    IsIso (derivedColimitComparison L' LJ' (derivedColimitCounit L' LJ' hW')
      (Φ.mapCocone c)) := by
  let _ := isLocalization_diagram_of_levelwise LJ hW
  let _ := isLocalization_diagram_of_levelwise LJ' hW'
  let P := (Functor.whiskeringRight J C C').obj Φ
  let _ : IsIso (derivedColimitComparison L LJ (derivedColimitCounit L LJ hW) c) := h
  let _ : IsIso ((totalLeftDerivedCounit LJ LJ' P).app F) :=
    isIso_totalLeftDerivedCounit_postcomp_of_levelwise LJ LJ' Φ hW hCof hF
  let _ : IsIso ((totalLeftDerivedCounit L L' Φ).app c.pt) :=
    (isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant Φ L L' _ _).1
      (isLeftDerivedFunctor_totalLeftDerived L L' Φ) c.pt hX
  have hnat := (totalLeftDerivedCounit L L' Φ).naturality (colimit.desc F c)
  simp only [Functor.comp_map] at hnat
  have hq := congrArg (fun f ↦ L'.map f) (preservesColimitIso_hom_comp_mapCocone_desc Φ c)
  simp only [L'.map_comp] at hq
  have hcomp := derivedColimitPostcompIso_hom_app_comp L L' LJ LJ' Φ hW hW' F
  simp only [leftDerivedCompCounit_app, Functor.whiskeringRight_obj_obj, colim_obj] at hcomp
  have heq : ((derivedColimitPostcompIso L L' LJ LJ' Φ hW hW').hom.app (LJ.obj F) ≫
      (derivedColimit L' LJ' hW').map ((totalLeftDerivedCounit LJ LJ' P).app F)) ≫
      derivedColimitComparison L' LJ' (derivedColimitCounit L' LJ' hW') (Φ.mapCocone c) =
    (totalLeftDerived L L' Φ).map
      (derivedColimitComparison L LJ (derivedColimitCounit L LJ hW) c) ≫
      (totalLeftDerivedCounit L L' Φ).app c.pt := by
    simp only [derivedColimitComparison_eq, Functor.map_comp]
    dsimp only [P]
    slice_lhs 1 3 => rw [hcomp]
    slice_lhs 3 4 => rw [hq]
    slice_lhs 2 3 => rw [← hnat]
    simp only [Category.assoc]
  rw [← isIso_comp_left_iff ((derivedColimitPostcompIso L L' LJ LJ' Φ hW hW').hom.app
    (LJ.obj F) ≫ (derivedColimit L' LJ' hW').map ((totalLeftDerivedCounit LJ LJ' P).app F))]
  rw [heq]
  infer_instance

/-- **ModelCategories §3.1.5.** A left Quillen functor preserving the initial object and
`J`-colimits preserves homotopy-colimit cocones under the stated diagram model hypotheses.
The target levelwise-cofibrancy hypothesis `hCof'` is retained exactly as in the roadmap;
this derived-functor proof uses only its source counterpart `hCof`. -/
theorem isHomotopyColimitCocone_postcomp
    (Φ : C ⥤ C') [IsLeftQuillen Φ] [PreservesColimit (Functor.empty.{0} C) Φ]
    [PreservesColimitsOfShape J Φ]
    [IsLeftQuillen ((Functor.whiskeringRight J C C').obj Φ)]
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    (hW' : weakEquivalences (J ⥤ C') = (weakEquivalences C').functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    [(colimConstAdj (J := J) (C := C')).IsQuillen]
    (hCof : ∀ {G : J ⥤ C}, IsCofibrant G → ∀ j, IsCofibrant (G.obj j))
    (_hCof' : ∀ {G : J ⥤ C'}, IsCofibrant G → ∀ j, IsCofibrant (G.obj j))
    {F : J ⥤ C} (c : Cocone F) (hF : ∀ j, IsCofibrant (F.obj j))
    (hX : IsCofibrant c.pt)
    (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    IsHomotopyColimitCocone (weakEquivalences C') L' LJ' (Φ.mapCocone c) := by
  let _ := derivedColimit_isLeftDerivedFunctor L LJ hW
  let _ := derivedColimit_isLeftDerivedFunctor L' LJ' hW'
  apply (isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
    (weakEquivalences C') L' LJ' (derivedColimitAdjunction L' LJ' hW')
    (derivedColimitAdjunction_unit_compatibility L' LJ' hW') (Φ.mapCocone c)).2
  exact isIso_derivedColimitComparison_postcomp L L' LJ LJ' Φ hW hW' hCof c hF hX
    ((isHomotopyColimitCocone_iff_isIso_derivedColimitComparison
      (weakEquivalences C) L LJ (derivedColimitAdjunction L LJ hW)
      (derivedColimitAdjunction_unit_compatibility L LJ hW) c).1 h)


end Quillen

end HomotopicalAlgebra
