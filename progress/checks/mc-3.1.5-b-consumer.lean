/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsPreservation
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer

/-!
# Consumers of preservation of homotopy colimits by left Quillen functors

The identity-functor instance recovers the original homotopy-colimit cocone. Explicit non-vacuity
is witnessed by the standard cofibrant resolution of a one-object bounded-below cochain diagram.
-/

public section

noncomputable section

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

open CategoryTheory.Limits CategoryTheory.Localization

namespace Quillen

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [SmallCategory J]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [HasColimitsOfShape J C]
  [ModelCategory (J ⥤ C)]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
  (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization ((weakEquivalences C).functorCategory J)]

/-- The identity-functor consumer of §3.1.5, recovering the given homotopy-colimit cocone. -/
theorem isHomotopyColimitCocone_id
    (hW : weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J)
    [(colimConstAdj (J := J) (C := C)).IsQuillen]
    (hCof : ∀ {G : J ⥤ C}, IsCofibrant G → ∀ j, IsCofibrant (G.obj j))
    {F : J ⥤ C} (c : Cocone F) (hF : ∀ j, IsCofibrant (F.obj j))
    (hX : IsCofibrant c.pt) (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c := by
  let _ : IsLeftQuillen ((Functor.whiskeringRight J C C).obj (𝟭 C)) := by
    apply IsLeftQuillen.of
    · intro X Y f hf
      exact hf
    · intro X Y f hf
      exact hf
  exact isHomotopyColimitCocone_postcomp L L LJ LJ (𝟭 C) hW hW hCof hCof c hF hX h

end Quillen

namespace DerivedColimitsPreservationConsumer

open DerivedColimitsConsumer DerivedColimitsConsumer.PUnitDiagram

/-- Bounded-below cochain complexes of abelian groups are the concrete base model category. -/
abbrev ConsumerC := DerivedColimitsConsumer.PUnitDiagram.ConsumerC

/-- The concrete base model structure. -/
local instance consumerModelCategory : ModelCategory ConsumerC :=
  DerivedAdjunctionConsumer.canonicalModelCategory

/-- Cofibrations on one-object diagrams are detected by the canonical evaluation equivalence. -/
local instance diagramCofibrations : CategoryWithCofibrations (Discrete PUnit ⥤ ConsumerC) where
  cofibrations := (cofibrations ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- Fibrations on one-object diagrams are detected by the canonical evaluation equivalence. -/
local instance diagramFibrations : CategoryWithFibrations (Discrete PUnit ⥤ ConsumerC) where
  fibrations := (fibrations ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- Weak equivalences on one-object diagrams are detected by evaluation. -/
local instance diagramWeakEquivalences :
    CategoryWithWeakEquivalences (Discrete PUnit ⥤ ConsumerC) where
  weakEquivalences :=
    (weakEquivalences ConsumerC).inverseImage (Functor.equiv (C := ConsumerC)).functor

/-- The transported model structure on one-object diagrams. -/
local instance consumerDiagramModelCategory : ModelCategory (Discrete PUnit ⥤ ConsumerC) :=
  DerivedColimitsConsumer.PUnitDiagram.diagramModelCategory

/-- The constant-diagram functor is right Quillen for the transported structure. -/
local instance constIsRightQuillen :
    IsRightQuillen (Functor.const (Discrete PUnit) : ConsumerC ⥤ (Discrete PUnit ⥤ ConsumerC)) := by
  apply IsRightQuillen.of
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

/-- Cofibrant one-object diagrams are levelwise cofibrant for the transported structure. -/
lemma isCofibrant_obj_of_isCofibrant_diagram {G : Discrete PUnit ⥤ ConsumerC}
    (hG : IsCofibrant G) (j : Discrete PUnit) : IsCofibrant (G.obj j) := by
  have hj : j = ⟨PUnit.unit⟩ := Subsingleton.elim _ _
  subst j
  change IsCofibrant ((Functor.equiv (C := ConsumerC)).functor.obj G)
  rw [isCofibrant_iff_of_isInitial
    ((Functor.equiv (C := ConsumerC)).functor.map (initial.to G))
    (initialIsInitial.isInitialObj (Functor.equiv (C := ConsumerC)).functor
      (⊥_ (Discrete PUnit ⥤ ConsumerC)))]
  rw [HomotopicalAlgebra.cofibration_iff]
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff] at hG
  exact hG

/-- Explicit non-vacuity for §3.1.5: the identity functor acts on the standard cofibrant
resolution of any one-object bounded-below cochain diagram. -/
theorem standardResolution_colimitCocone_isHomotopyColimit_id
    (F : Discrete PUnit ⥤ ConsumerC) :
    IsHomotopyColimitCocone (weakEquivalences ConsumerC) (weakEquivalences ConsumerC).Q
      (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
      (colimit.cocone (CofibrantObject.HoCat.resolutionObj F)) := by
  exact Quillen.isHomotopyColimitCocone_id (weakEquivalences ConsumerC).Q
    (((weakEquivalences ConsumerC).functorCategory (Discrete PUnit)).Q)
    DerivedColimitsConsumer.PUnitDiagram.diagram_weakEquivalences_eq_levelwise
    (fun {_} hG j ↦ isCofibrant_obj_of_isCofibrant_diagram hG j)
    (colimit.cocone (CofibrantObject.HoCat.resolutionObj F))
    (fun j ↦ isCofibrant_obj_of_isCofibrant_diagram inferInstance j)
    (Quillen.isCofibrant_colimit inferInstance)
    (DerivedColimitsConsumer.PUnitDiagram.standardResolution_colimitCocone_isHomotopyColimit F)

end DerivedColimitsPreservationConsumer

end HomotopicalAlgebra
