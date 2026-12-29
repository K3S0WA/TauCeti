/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedAdjunctionConsumer
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import Mathlib.CategoryTheory.PUnit

/-!
# Consumers of derived colimits and cofibrant resolutions

The ordinary colimit cocone of a cofibrant diagram exhibits a homotopy colimit. The some/every
cofibrant-resolution characterization also transfers a weak-equivalence witness from one
cofibrant resolution to any other.

For a concrete non-vacuity check, the injective model structure on bounded-below cochain
complexes of abelian groups is transported along the canonical equivalence between one-object
diagrams and objects. The constant-diagram functor is right Quillen by construction. Thus the
ordinary colimit cocone of a standard cofibrant resolution is an explicit homotopy colimit.
-/

public section

noncomputable section

namespace HomotopicalAlgebra.DerivedColimitsConsumer

open CategoryTheory Category Limits MorphismProperty
open CategoryTheory.Localization
open CategoryTheory.Functor

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasColimitsOfShape J C]
  [ModelCategory (J ⥤ C)]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

/-- The ordinary colimit cocone of a cofibrant diagram exhibits a homotopy colimit. -/
theorem isHomotopyColimitCocone_colimitCocone_of_isCofibrant
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F : J ⥤ C} (hF : IsCofibrant F) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ (colimit.cocone F) := by
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ hW (𝟙 F) inferInstance hF (colimit.cocone F)).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj (colimit.cocone F)) =
      𝟙 (colimit F) := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq]
  infer_instance

include L LJ in
/-- A weak-equivalence witness for one cofibrant resolution transfers to every other cofibrant
resolution, using both the some-resolution and every-resolution forms of §3.1.4. -/
theorem weakEquivalence_colimit_desc_precompose_of_cofibrant_resolution
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    {F F' F'' : J ⥤ C} (c : Cocone F) (τ : F' ⟶ F) (hτ : WeakEquivalence τ)
    (hF' : IsCofibrant F')
    (hq : WeakEquivalence (colimit.desc F' ((Cocone.precompose τ).obj c)))
    (σ : F'' ⟶ F) (hσ : WeakEquivalence σ) (hF'' : IsCofibrant F'') :
    WeakEquivalence (colimit.desc F'' ((Cocone.precompose σ).obj c)) := by
  apply (Quillen.isHomotopyColimitCocone_iff_forall_cofibrant_resolution L LJ hW c).1
    ((Quillen.isHomotopyColimitCocone_iff_exists_cofibrant_resolution L LJ hW c).2
      ⟨F', τ, hF', hτ, hq⟩) σ hF'' hσ

/-- The identity functor preserves homotopy-colimit cocones by §3.1.5. The local instance
rewrites postcomposition by the identity to the identity on the diagram category; arbitrary
postcomposition still requires its own left-Quillen hypothesis. -/
theorem isHomotopyColimitCocone_mapCocone_id
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    (hCof : ∀ {F' : J ⥤ C}, IsCofibrant F' → ∀ j, IsCofibrant (F'.obj j))
    {F : J ⥤ C} (c : Cocone F) (hc : IsCofibrant c.pt)
    (hF : ∀ j, IsCofibrant (F.obj j))
    (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ ((𝟭 C).mapCocone c) := by
  let _ : IsLeftQuillen ((Functor.whiskeringRight J C C).obj (𝟭 C)) := by
    rw [Functor.whiskeringRight_obj_id]
    infer_instance
  exact Quillen.isHomotopyColimitCocone_mapCocone L LJ L LJ hW hW (𝟭 C)
    hCof hCof c hc hF h

namespace PUnitDiagram

/-- Bounded-below cochain complexes of abelian groups are the concrete base model category. -/
abbrev ConsumerC := DerivedAdjunctionConsumer.ConsumerC

/-- The concrete base model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  DerivedAdjunctionConsumer.canonicalModelCategory

/-- Cofibrations on one-object diagrams are detected by evaluation. -/
local instance diagramCofibrations : CategoryWithCofibrations (Discrete PUnit ⥤ ConsumerC) where
  cofibrations := (cofibrations ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- Fibrations on one-object diagrams are detected by evaluation. -/
local instance diagramFibrations : CategoryWithFibrations (Discrete PUnit ⥤ ConsumerC) where
  fibrations := (fibrations ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- Weak equivalences on one-object diagrams are detected by evaluation. -/
local instance diagramWeakEquivalences :
    CategoryWithWeakEquivalences (Discrete PUnit ⥤ ConsumerC) where
  weakEquivalences :=
    (weakEquivalences ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- Transport the concrete model structure to one-object diagrams. -/
@[expose, instance_reducible]
noncomputable def diagramModelCategory : ModelCategory (Discrete PUnit ⥤ ConsumerC) :=
  ModelCategory.transport (Functor.equiv (C := ConsumerC)) rfl rfl rfl

/-- The concrete one-object diagram model structure. -/
local instance consumerDiagramModelCategory : ModelCategory (Discrete PUnit ⥤ ConsumerC) :=
  diagramModelCategory

/-- The transported weak equivalences are exactly the levelwise weak equivalences. -/
theorem diagram_weakEquivalences_eq_levelwise :
    weakEquivalences (Discrete PUnit ⥤ ConsumerC) =
      (weakEquivalences ConsumerC).functorCategory (Discrete PUnit) := by
  ext F G τ
  constructor
  · intro h j
    have hj : j = ⟨PUnit.unit⟩ := Subsingleton.elim _ _
    subst j
    exact h
  · intro h
    exact h ⟨PUnit.unit⟩

/-- In the transported one-object diagram structure, cofibrant diagrams are levelwise cofibrant. -/
theorem isCofibrant_levelwise {F : Discrete PUnit ⥤ ConsumerC} (hF : IsCofibrant F)
    (j : Discrete PUnit) : IsCofibrant (F.obj j) := by
  have hj : j = ⟨PUnit.unit⟩ := Subsingleton.elim _ _
  subst j
  rw [isCofibrant_iff_of_isInitial ((initial.to F).app ⟨PUnit.unit⟩)
    (initialIsInitial.isInitialObj
      ((evaluation (Discrete PUnit) ConsumerC).obj ⟨PUnit.unit⟩) (⊥_ _))]
  have h := (cofibration_iff (initial.to F)).1 hF
  exact (cofibration_iff _).2 h

/-- The constant-diagram functor is right Quillen for the transported structure. -/
local instance constIsRightQuillen :
    IsRightQuillen
      (Functor.const (Discrete PUnit) : ConsumerC ⥤ (Discrete PUnit ⥤ ConsumerC)) := by
  refine { fibrations_le := ?_, trivialFibrations_le := ?_ }
  · intro X Y f hf
    change fibrations ConsumerC f
    exact hf
  · intro X Y f hf
    change trivialFibrations ConsumerC f
    exact hf

/-- The concrete colimit-constant adjunction is Quillen. -/
local instance colimConstAdjIsQuillen :
    (colimConstAdj (J := Discrete PUnit) (C := ConsumerC)).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

/-- A cofibrant one-object diagram has a homotopy-colimit cocone given by its ordinary colimit. -/
theorem colimitCocone_isHomotopyColimit (F : Discrete PUnit ⥤ ConsumerC)
    (hF : IsCofibrant F) :
    IsHomotopyColimitCocone (weakEquivalences ConsumerC) (weakEquivalences ConsumerC).Q
      (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
      (colimit.cocone F) :=
  isHomotopyColimitCocone_colimitCocone_of_isCofibrant (weakEquivalences ConsumerC).Q
    (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
    diagram_weakEquivalences_eq_levelwise hF

/-- Explicit non-vacuity: the ordinary colimit of the standard cofibrant resolution of any
one-object cochain diagram exhibits its homotopy colimit. -/
theorem standardResolution_colimitCocone_isHomotopyColimit (F : Discrete PUnit ⥤ ConsumerC) :
    IsHomotopyColimitCocone (weakEquivalences ConsumerC) (weakEquivalences ConsumerC).Q
      (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
      (colimit.cocone (CofibrantObject.HoCat.resolutionObj F)) :=
  colimitCocone_isHomotopyColimit (CofibrantObject.HoCat.resolutionObj F) inferInstance

/-- Explicit non-vacuity for §3.1.5: the identity on bounded-below cochain complexes preserves
the ordinary-colimit homotopy-colimit cocone of the standard cofibrant resolution of any
one-object diagram. The point and levelwise cofibrancy inputs are proved, not assumed. -/
theorem standardResolution_mapCocone_id_isHomotopyColimit (F : Discrete PUnit ⥤ ConsumerC) :
    IsHomotopyColimitCocone (weakEquivalences ConsumerC) (weakEquivalences ConsumerC).Q
      (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
      ((𝟭 ConsumerC).mapCocone
        (colimit.cocone (CofibrantObject.HoCat.resolutionObj F))) :=
  isHomotopyColimitCocone_mapCocone_id (weakEquivalences ConsumerC).Q
    (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
    diagram_weakEquivalences_eq_levelwise isCofibrant_levelwise
    (colimit.cocone (CofibrantObject.HoCat.resolutionObj F))
    (Quillen.isCofibrant_colimit inferInstance)
    (fun j ↦ isCofibrant_levelwise inferInstance j)
    (standardResolution_colimitCocone_isHomotopyColimit F)

end PUnitDiagram

end HomotopicalAlgebra.DerivedColimitsConsumer
