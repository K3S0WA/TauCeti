/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.Basic
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Accessibility of the small-object middle-object functor

This is a standalone candidate for WeakFactorizationSystems §2.1.3. General auxiliary
accessibility lemmas are candidates for their indicated mathematical homes; they are not
roadmap-specific wrappers around the conclusion.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

namespace SmallObject

open MorphismProperty

variable {C : Type u} [Category.{v} C]

section AccessibleColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {K : Type u₃} [Category.{v₃} K] (F : K ⥤ D ⥤ E)

#check @HasColimitsOfShape
#check @HasColimitsOfShape.has_colimit
example {J : Type w} [SmallCategory J] [HasColimitsOfShape J E] (G : J ⥤ D) :
    HasColimit G := inferInstance

/-- The two-variable diagram obtained by evaluating a diagram of functors after a fixed
functor. This is used to express interchange of the two colimits explicitly. -/
def Functor.precompDiagram {J : Type w} [SmallCategory J] (G : J ⥤ D) : K ⥤ J ⥤ E :=
  F ⋙ (Functor.whiskeringLeft J D E).obj G

/-- The isomorphism induced by preservation of a colimit at each vertex of a diagram of
functors. -/
noncomputable def Functor.colimitPreservePointIso {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J E] [HasColimitsOfShape K E] (G : J ⥤ D)
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit (F ⋙ (evaluation D E).obj (colimit G)) ≅
      colimit (Functor.precompDiagram F G ⋙ colim) := by
  let e : F ⋙ (evaluation D E).obj (colimit G) ≅
      Functor.precompDiagram F G ⋙ colim :=
    NatIso.ofComponents (fun k ↦ preservesColimitIso (F.obj k) G) (by
      intro k k' φ
      apply colimit.hom_ext
      intro j
      simp [Functor.precompDiagram, preservesColimitIso_hom_ι])
  exact HasColimit.isoOfNatIso e

/-- Interchange of a pointwise colimit of functors with a colimit in their common source. -/
noncomputable def Functor.colimitPostIso {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J E] [HasColimitsOfShape K E] (G : J ⥤ D)
    [∀ k, PreservesColimit G (F.obj k)] :
    (colimit F).obj (colimit G) ≅ colimit (G ⋙ colimit F) :=
  colimitObjIsoColimitCompEvaluation F (colimit G) ≪≫
    Functor.colimitPreservePointIso F G ≪≫
    (colimitFlipCompColimIsoColimitCompColim (Functor.precompDiagram F G)).symm ≪≫
    HasColimit.isoOfNatIso
      ((colimitFlipIsoCompColim (Functor.precompDiagram F G).flip).symm ≪≫
        colimitCompWhiskeringLeftIsoCompColimit F G)

/-- The interchange isomorphism is the canonical comparison morphism. -/
lemma Functor.colimitPostIso_hom {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J E] [HasColimitsOfShape K E] (G : J ⥤ D)
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit.post G (colimit F) = (Functor.colimitPostIso F G).hom := by
  apply colimit.hom_ext
  intro j
  simp [Functor.colimitPostIso, Functor.colimitPreservePointIso, Functor.precompDiagram,
    colimitCompWhiskeringLeftIsoCompColimit]

/-- A pointwise colimit of `κ`-accessible functors is `κ`-accessible. This is a candidate for
`Mathlib.CategoryTheory.Presentable.Basic`. -/
lemma Functor.isCardinalAccessible_colimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K E] [∀ k, (F.obj k).IsCardinalAccessible κ] :
    (colimit F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have (k : K) := Functor.preservesColimitsOfShape_of_isCardinalAccessible (F.obj k) κ J
  apply PreservesColimit.mk'
  intro hG
  apply preservesColimit_of_isIso_post
  rw [Functor.colimitPostIso_hom]
  infer_instance

/-- Any colimit cocone of `κ`-accessible functors has a `κ`-accessible point. -/
lemma Functor.isCardinalAccessible_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ := by
  let _ := Functor.isCardinalAccessible_colimit F κ
  exact Functor.isCardinalAccessible_of_natIso
    (hc.coconePointUniqueUpToIso (colimit.isColimit F)).symm κ

end AccessibleColimits

end SmallObject
end CategoryTheory
