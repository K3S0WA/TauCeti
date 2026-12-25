/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.Factorization

/-!
# Accessible factor and replacement functors

The first and second factors of a functorial factorization with an accessible middle-object
functor are accessible endofunctors of the arrow category. On a model category, factorizing the
map from the initial object gives cofibrant replacement, and factorizing the map to the terminal
object gives fibrant replacement. Both replacement functors are accessible.

The factor functors are the existing `FunctorialFactorizationData.lFun` and
`FunctorialFactorizationData.rFun`. No additional factorization structure is introduced.
-/

public section

namespace CategoryTheory

open Limits

universe w v u

namespace Arrow

variable (C : Type u) [Category.{v} C]

/-- The functor sending an object to the arrow from the initial object. -/
@[expose]
noncomputable def initialMap [HasInitial C] : C ⥤ Arrow C where
  obj X := CategoryTheory.Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (by simp)

/-- The functor sending an object to the arrow to the terminal object. -/
@[expose]
noncomputable def terminalMap [HasTerminal C] : C ⥤ Arrow C where
  obj X := CategoryTheory.Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (by simp)

@[simp] lemma initialMap_obj_left [HasInitial C] (X : C) :
    ((initialMap C).obj X).left = ⊥_ C := rfl

@[simp] lemma initialMap_obj_right [HasInitial C] (X : C) :
    ((initialMap C).obj X).right = X := rfl

@[simp] lemma initialMap_obj_hom [HasInitial C] (X : C) :
    ((initialMap C).obj X).hom = initial.to X := rfl

@[simp] lemma initialMap_map_left [HasInitial C] {X Y : C} (f : X ⟶ Y) :
    ((initialMap C).map f).left = 𝟙 (⊥_ C) := rfl

@[simp] lemma initialMap_map_right [HasInitial C] {X Y : C} (f : X ⟶ Y) :
    ((initialMap C).map f).right = f := rfl

@[simp] lemma terminalMap_obj_left [HasTerminal C] (X : C) :
    ((terminalMap C).obj X).left = X := rfl

@[simp] lemma terminalMap_obj_right [HasTerminal C] (X : C) :
    ((terminalMap C).obj X).right = ⊤_ C := rfl

@[simp] lemma terminalMap_obj_hom [HasTerminal C] (X : C) :
    ((terminalMap C).obj X).hom = terminal.from X := rfl

@[simp] lemma terminalMap_map_left [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    ((terminalMap C).map f).left = f := rfl

@[simp] lemma terminalMap_map_right [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    ((terminalMap C).map f).right = 𝟙 (⊤_ C) := rfl

/-- The initial-map functor is `κ`-accessible: on a filtered shape, its source cocone is the
constant initial-object cocone and its target cocone is the original colimit cocone. -/
lemma isCardinalAccessible_initialMap [HasInitial C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (initialMap C).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let _ : IsConnected J := IsFiltered.isConnected J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitConstCocone J (⊥_ C)
    · exact isColimitOfPreserves (𝟭 C) hc⟩ }

/-- The terminal-map functor is `κ`-accessible: on a filtered shape, its target cocone is the
constant terminal-object cocone and its source cocone is the original colimit cocone. -/
lemma isCardinalAccessible_terminalMap [HasTerminal C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (terminalMap C).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let _ : IsConnected J := IsFiltered.isConnected J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves (𝟭 C) hc
    · exact isColimitConstCocone J (⊤_ C)⟩ }

/-- The initial-map functor is accessible. -/
lemma initialMap_isAccessible [HasInitial C] : (initialMap C).IsAccessible.{w} :=
  ⟨.aleph0, inferInstance, isCardinalAccessible_initialMap C .aleph0⟩

/-- The terminal-map functor is accessible. -/
lemma terminalMap_isAccessible [HasTerminal C] : (terminalMap C).IsAccessible.{w} :=
  ⟨.aleph0, inferInstance, isCardinalAccessible_terminalMap C .aleph0⟩

end Arrow

namespace MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- The first-factor endofunctor preserves `κ`-filtered colimits when the middle-object functor
does. Its two endpoint cocones are preserved by `Arrow.leftFunc` and by the middle functor. -/
lemma isCardinalAccessible_lFun (F : FunctorialFactorizationData L R)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [F.Z.IsCardinalAccessible κ] : (lFun F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := F.Z.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.leftFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · change IsColimit (Arrow.leftFunc.mapCocone c)
      exact isColimitOfPreserves Arrow.leftFunc hc
    · change IsColimit (F.Z.mapCocone c)
      exact isColimitOfPreserves F.Z hc⟩ }

/-- The second-factor endofunctor preserves `κ`-filtered colimits when the middle-object functor
does. Its two endpoint cocones are preserved by the middle functor and by `Arrow.rightFunc`. -/
lemma isCardinalAccessible_rFun (F : FunctorialFactorizationData L R)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [F.Z.IsCardinalAccessible κ] : (rFun F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  have := F.Z.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (Arrow.rightFunc : Arrow C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · change IsColimit (F.Z.mapCocone c)
      exact isColimitOfPreserves F.Z hc
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves Arrow.rightFunc hc⟩ }

/-- The first-factor endofunctor is accessible when the middle-object functor is accessible. -/
lemma lFun_isAccessible [IsAccessibleCategory.{w} C] (F : FunctorialFactorizationData L R)
    [F.Z.IsAccessible.{w}] : (lFun F).IsAccessible.{w} := by
  obtain ⟨κ, _, _, hC, _, _, hleft, hZ, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair (Arrow.leftFunc : Arrow C ⥤ C) F.Z
  let _ : IsCardinalAccessibleCategory C κ := hC
  let _ : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ := hleft
  let _ : F.Z.IsCardinalAccessible κ := hZ
  exact ⟨κ, inferInstance, isCardinalAccessible_lFun F κ⟩

/-- The second-factor endofunctor is accessible when the middle-object functor is accessible. -/
lemma rFun_isAccessible [IsAccessibleCategory.{w} C] (F : FunctorialFactorizationData L R)
    [F.Z.IsAccessible.{w}] : (rFun F).IsAccessible.{w} := by
  obtain ⟨κ, _, _, hC, _, _, hright, hZ, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair (Arrow.rightFunc : Arrow C ⥤ C) F.Z
  let _ : IsCardinalAccessibleCategory C κ := hC
  let _ : (Arrow.rightFunc : Arrow C ⥤ C).IsCardinalAccessible κ := hright
  let _ : F.Z.IsCardinalAccessible κ := hZ
  exact ⟨κ, inferInstance, isCardinalAccessible_rFun F κ⟩

end MorphismProperty.FunctorialFactorizationData

end CategoryTheory

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open Limits HomotopicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Cofibrant replacement obtained by factorizing the map from the initial object. -/
@[expose]
noncomputable def cofibrantReplacement
    (F : (cofibrations C).FunctorialFactorizationData (trivialFibrations C)) : C ⥤ C :=
  CategoryTheory.Arrow.initialMap C ⋙ F.Z

/-- Fibrant replacement obtained by factorizing the map to the terminal object. -/
@[expose]
noncomputable def fibrantReplacement
    (F : (trivialCofibrations C).FunctorialFactorizationData (fibrations C)) : C ⥤ C :=
  CategoryTheory.Arrow.terminalMap C ⋙ F.Z

variable (F : (cofibrations C).FunctorialFactorizationData (trivialFibrations C))

@[simp] lemma cofibrantReplacement_obj (X : C) :
    (cofibrantReplacement F).obj X = F.Z.obj (CategoryTheory.Arrow.mk (initial.to X)) := rfl

@[simp] lemma cofibrantReplacement_map {X Y : C} (f : X ⟶ Y) :
    (cofibrantReplacement F).map f = F.Z.map ((CategoryTheory.Arrow.initialMap C).map f) := rfl

/-- The trivial fibration from the cofibrant replacement to the original object. -/
@[expose]
noncomputable def cofibrantReplacementCounit : cofibrantReplacement F ⟶ 𝟭 C where
  app X := F.p.app ((CategoryTheory.Arrow.initialMap C).obj X)
  naturality _ _ f := F.p.naturality ((CategoryTheory.Arrow.initialMap C).map f)

@[simp] lemma cofibrantReplacementCounit_app (X : C) :
    (cofibrantReplacementCounit F).app X = F.p.app (CategoryTheory.Arrow.mk (initial.to X)) := rfl

lemma cofibrantReplacementCounit_app_trivialFibration (X : C) :
    (trivialFibrations C) ((cofibrantReplacementCounit F).app X) :=
  F.hp _

lemma cofibrantReplacement_obj_isCofibrant (X : C) :
    IsCofibrant ((cofibrantReplacement F).obj X) := by
  change Cofibration (initial.to ((cofibrantReplacement F).obj X))
  rw [show initial.to ((cofibrantReplacement F).obj X) =
    F.i.app (CategoryTheory.Arrow.mk (initial.to X)) from Subsingleton.elim _ _]
  exact ⟨F.hi _⟩

/-- Accessibility of cofibrant replacement follows by composition with the initial-map functor. -/
lemma cofibrantReplacement_isAccessible [F.Z.IsAccessible.{w}] :
    (cofibrantReplacement F).IsAccessible.{w} := by
  let _ : (CategoryTheory.Arrow.initialMap C).IsAccessible.{w} :=
    CategoryTheory.Arrow.initialMap_isAccessible C
  change (CategoryTheory.Arrow.initialMap C ⋙ F.Z).IsAccessible.{w}
  infer_instance

variable (G : (trivialCofibrations C).FunctorialFactorizationData (fibrations C))

@[simp] lemma fibrantReplacement_obj (X : C) :
    (fibrantReplacement G).obj X = G.Z.obj (CategoryTheory.Arrow.mk (terminal.from X)) := rfl

@[simp] lemma fibrantReplacement_map {X Y : C} (f : X ⟶ Y) :
    (fibrantReplacement G).map f = G.Z.map ((CategoryTheory.Arrow.terminalMap C).map f) := rfl

/-- The trivial cofibration from an object to its fibrant replacement. -/
@[expose]
noncomputable def fibrantReplacementUnit : 𝟭 C ⟶ fibrantReplacement G where
  app X := G.i.app ((CategoryTheory.Arrow.terminalMap C).obj X)
  naturality _ _ f := G.i.naturality ((CategoryTheory.Arrow.terminalMap C).map f)

@[simp] lemma fibrantReplacementUnit_app (X : C) :
    (fibrantReplacementUnit G).app X = G.i.app (CategoryTheory.Arrow.mk (terminal.from X)) := rfl

lemma fibrantReplacementUnit_app_trivialCofibration (X : C) :
    (trivialCofibrations C) ((fibrantReplacementUnit G).app X) :=
  G.hi _

lemma fibrantReplacement_obj_isFibrant (X : C) :
    IsFibrant ((fibrantReplacement G).obj X) := by
  change Fibration (terminal.from ((fibrantReplacement G).obj X))
  rw [show terminal.from ((fibrantReplacement G).obj X) =
    G.p.app (CategoryTheory.Arrow.mk (terminal.from X)) from Subsingleton.elim _ _]
  exact ⟨G.hp _⟩

/-- Accessibility of fibrant replacement follows by composition with the terminal-map functor. -/
lemma fibrantReplacement_isAccessible [G.Z.IsAccessible.{w}] :
    (fibrantReplacement G).IsAccessible.{w} := by
  let _ : (CategoryTheory.Arrow.terminalMap C).IsAccessible.{w} :=
    CategoryTheory.Arrow.terminalMap_isAccessible C
  change (CategoryTheory.Arrow.terminalMap C ⋙ G.Z).IsAccessible.{w}
  infer_instance

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace HomotopicalAlgebra.IsAccessibleModel

open CategoryTheory MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An accessible model category has a cofibration/trivial-fibration factorization with accessible
first and second factors and accessible cofibrant replacement. -/
theorem exists_cofibrationFactorization_accessible (h : IsAccessibleModel.{w} C) :
    ∃ F : (cofibrations C).FunctorialFactorizationData (trivialFibrations C),
      F.lFun.IsAccessible.{w} ∧ F.rFun.IsAccessible.{w} ∧
        F.cofibrantReplacement.IsAccessible.{w} := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  obtain ⟨F, hF⟩ := h.exists_cofibrations
  let _ : F.Z.IsAccessible.{w} := hF
  exact ⟨F, F.lFun_isAccessible, F.rFun_isAccessible, F.cofibrantReplacement_isAccessible⟩

/-- An accessible model category has a trivial-cofibration/fibration factorization with accessible
first and second factors and accessible fibrant replacement. -/
theorem exists_trivialCofibrationFactorization_accessible (h : IsAccessibleModel.{w} C) :
    ∃ F : (trivialCofibrations C).FunctorialFactorizationData (fibrations C),
      F.lFun.IsAccessible.{w} ∧ F.rFun.IsAccessible.{w} ∧
        F.fibrantReplacement.IsAccessible.{w} := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  obtain ⟨F, hF⟩ := h.exists_trivialCofibrations
  let _ : F.Z.IsAccessible.{w} := hF
  exact ⟨F, F.lFun_isAccessible, F.rFun_isAccessible, F.fibrantReplacement_isAccessible⟩

end HomotopicalAlgebra.IsAccessibleModel
