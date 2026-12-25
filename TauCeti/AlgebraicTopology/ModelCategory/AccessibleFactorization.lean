/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.Factorization

/-!
# Accessible factor and replacement functors

A natural transformation between accessible functors on an arrow category determines an accessible
endofunctor of that arrow category. Applied to the two natural transformations in functorial
factorization data, this proves accessibility of the first- and second-factor endofunctors.
-/

public section

namespace CategoryTheory

open Limits

universe w v u

variable {C : Type u} [Category.{v} C]

namespace Arrow

/-- The arrow endofunctor associated to a natural transformation between functors on `Arrow C`.
Its value on `f` is the component `α.app f`, and its two morphism components are obtained by
applying the source and target functors. -/
@[expose]
def ofNatTrans {F G : Arrow C ⥤ C} (α : F ⟶ G) : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (α.app f)
  map φ := Arrow.homMk (F.map φ) (G.map φ) (α.naturality φ)

@[simp]
lemma ofNatTrans_obj_left {F G : Arrow C ⥤ C} (α : F ⟶ G) (f : Arrow C) :
    ((ofNatTrans α).obj f).left = F.obj f := rfl

@[simp]
lemma ofNatTrans_obj_right {F G : Arrow C ⥤ C} (α : F ⟶ G) (f : Arrow C) :
    ((ofNatTrans α).obj f).right = G.obj f := rfl

@[simp]
lemma ofNatTrans_obj_hom {F G : Arrow C ⥤ C} (α : F ⟶ G) (f : Arrow C) :
    ((ofNatTrans α).obj f).hom = α.app f := rfl

@[simp]
lemma ofNatTrans_map_left {F G : Arrow C ⥤ C} (α : F ⟶ G) {f g : Arrow C} (φ : f ⟶ g) :
    ((ofNatTrans α).map φ).left = F.map φ := rfl

@[simp]
lemma ofNatTrans_map_right {F G : Arrow C ⥤ C} (α : F ⟶ G) {f g : Arrow C} (φ : f ⟶ g) :
    ((ofNatTrans α).map φ).right = G.map φ := rfl

private lemma isCardinalAccessible_ofNatTrans {F G : Arrow C ⥤ C} (α : F ⟶ G)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [F.IsCardinalAccessible κ]
    [G.IsCardinalAccessible κ] : (ofNatTrans α).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves F hc
    · exact isColimitOfPreserves G hc⟩ }

/-- A natural transformation between accessible functors on `Arrow C` determines an accessible
arrow endofunctor. The colimit comparison is checked by the source and target projections. -/
lemma ofNatTrans_isAccessible [IsAccessibleCategory.{w} C] {F G : Arrow C ⥤ C}
    (α : F ⟶ G) [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (ofNatTrans α).IsAccessible.{w} := by
  obtain ⟨κ, _, h₁, _, _, _, h₅, h₆, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair F G
  let _ : IsCardinalAccessibleCategory (Arrow C) κ := h₁
  let _ : F.IsCardinalAccessible κ := h₅
  let _ : G.IsCardinalAccessible κ := h₆
  exact ⟨κ, inferInstance, isCardinalAccessible_ofNatTrans α κ⟩

end Arrow

namespace MorphismProperty.FunctorialFactorizationData

variable {L R : MorphismProperty C} (F : FunctorialFactorizationData L R)

/-- The first factor of an accessible functorial factorization is accessible. -/
lemma lFun_isAccessible [IsAccessibleCategory.{w} C] [F.Z.IsAccessible.{w}] :
    F.lFun.IsAccessible.{w} := by
  change (Arrow.ofNatTrans F.i).IsAccessible.{w}
  exact Arrow.ofNatTrans_isAccessible F.i

/-- The second factor of an accessible functorial factorization is accessible. -/
lemma rFun_isAccessible [IsAccessibleCategory.{w} C] [F.Z.IsAccessible.{w}] :
    F.rFun.IsAccessible.{w} := by
  change (Arrow.ofNatTrans F.p).IsAccessible.{w}
  exact Arrow.ofNatTrans_isAccessible F.p

end MorphismProperty.FunctorialFactorizationData

end CategoryTheory
