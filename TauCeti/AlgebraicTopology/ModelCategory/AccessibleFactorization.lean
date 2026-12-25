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
Factoring initial and terminal maps gives accessible cofibrant and fibrant replacements.

## Main definitions and results

* `CategoryTheory.Arrow.ofNatTrans`: the arrow endofunctor induced by a natural transformation.
* `CategoryTheory.Arrow.ofNatTrans_isAccessible`: accessibility by componentwise colimits.
* `FunctorialFactorizationData.lFun_isAccessible` and `rFun_isAccessible`: both factor functors.
* `FunctorialFactorizationData.cofibrantReplacement` and `fibrantReplacement`: middle objects of
  the factorizations of initial and terminal maps, with their accessibility and computation APIs.
* `IsAccessibleModel.exists_cofibrations_accessibleFactorization` and
  `IsAccessibleModel.exists_trivialCofibrations_accessibleFactorization`: explicit factorization
  data with all required accessibility conclusions for an accessible model category.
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


/-- The functor sending an object to the unique arrow from the initial object. -/
@[expose]
noncomputable def initialMap [HasInitial C] : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (by
    dsimp
    apply initialIsInitial.hom_ext)

/-- The functor sending an object to its unique arrow to the terminal object. -/
@[expose]
noncomputable def terminalMap [HasTerminal C] : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (by
    dsimp
    apply terminalIsTerminal.hom_ext)

@[simp]
lemma initialMap_obj_hom [HasInitial C] (X : C) :
    ((initialMap (C := C)).obj X).hom = initial.to X := rfl

@[simp]
lemma initialMap_map_left [HasInitial C] {X Y : C} (f : X ⟶ Y) :
    ((initialMap (C := C)).map f).left = 𝟙 _ := rfl

@[simp]
lemma initialMap_map_right [HasInitial C] {X Y : C} (f : X ⟶ Y) :
    ((initialMap (C := C)).map f).right = f := rfl

@[simp]
lemma terminalMap_obj_hom [HasTerminal C] (X : C) :
    ((terminalMap (C := C)).obj X).hom = terminal.from X := rfl

@[simp]
lemma terminalMap_map_left [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    ((terminalMap (C := C)).map f).left = f := rfl

@[simp]
lemma terminalMap_map_right [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    ((terminalMap (C := C)).map f).right = 𝟙 _ := rfl

private lemma initialMap_isCardinalAccessible [HasInitial C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (initialMap (C := C)).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact
      { desc := fun s ↦ initial.to s.pt
        fac := by intros; apply initialIsInitial.hom_ext
        uniq := by intros; apply initialIsInitial.hom_ext }
    · exact hc⟩ }

private lemma terminalMap_isCardinalAccessible [HasTerminal C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (terminalMap (C := C)).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let _ : IsConnected J := IsFiltered.isConnected J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact hc
    · exact isColimitConstCocone J (⊤_ C)⟩ }

/-- The initial-map functor is accessible: on filtered colimits its constant source component has
a colimit by initial-object extensionality, while its target component is the original diagram. -/
lemma initialMap_isAccessible [HasInitial C] :
    (initialMap (C := C)).IsAccessible.{w} :=
  ⟨Cardinal.aleph0, inferInstance, initialMap_isCardinalAccessible Cardinal.aleph0⟩

/-- The terminal-map functor is accessible: filtered indexing categories are connected, so the
constant terminal component has a colimit by terminal-object extensionality. -/
lemma terminalMap_isAccessible [HasTerminal C] :
    (terminalMap (C := C)).IsAccessible.{w} :=
  ⟨Cardinal.aleph0, inferInstance, terminalMap_isCardinalAccessible Cardinal.aleph0⟩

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


/-- The cofibrant replacement determined by functorial factorization data: factor the initial map
into `X` and take its middle object. -/
@[expose]
noncomputable def cofibrantReplacement [HasInitial C] : C ⥤ C :=
  Arrow.initialMap ⋙ F.Z

/-- The fibrant replacement determined by functorial factorization data: factor the terminal map
from `X` and take its middle object. -/
@[expose]
noncomputable def fibrantReplacement [HasTerminal C] : C ⥤ C :=
  Arrow.terminalMap ⋙ F.Z

@[simp]
lemma cofibrantReplacement_obj [HasInitial C] (X : C) :
    F.cofibrantReplacement.obj X = F.Z.obj ((Arrow.initialMap (C := C)).obj X) := rfl

@[simp]
lemma cofibrantReplacement_map [HasInitial C] {X Y : C} (f : X ⟶ Y) :
    F.cofibrantReplacement.map f = F.Z.map ((Arrow.initialMap (C := C)).map f) := rfl

@[simp]
lemma fibrantReplacement_obj [HasTerminal C] (X : C) :
    F.fibrantReplacement.obj X = F.Z.obj ((Arrow.terminalMap (C := C)).obj X) := rfl

@[simp]
lemma fibrantReplacement_map [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    F.fibrantReplacement.map f = F.Z.map ((Arrow.terminalMap (C := C)).map f) := rfl

/-- The first factor of the initial map exhibits the left-class structure of a cofibrant
replacement. -/
lemma cofibrantReplacement_i [HasInitial C] (X : C) :
    L (F.i.app ((Arrow.initialMap (C := C)).obj X)) := F.hi _

/-- The second factor of the initial map is the comparison from a cofibrant replacement. -/
lemma cofibrantReplacement_p [HasInitial C] (X : C) :
    R (F.p.app ((Arrow.initialMap (C := C)).obj X)) := F.hp _

/-- The first factor of the terminal map is the comparison to a fibrant replacement. -/
lemma fibrantReplacement_i [HasTerminal C] (X : C) :
    L (F.i.app ((Arrow.terminalMap (C := C)).obj X)) := F.hi _

/-- The second factor of the terminal map exhibits the right-class structure of a fibrant
replacement. -/
lemma fibrantReplacement_p [HasTerminal C] (X : C) :
    R (F.p.app ((Arrow.terminalMap (C := C)).obj X)) := F.hp _

/-- Cofibrant replacement is accessible when the middle-object functor is accessible. -/
lemma cofibrantReplacement_isAccessible [HasInitial C] [F.Z.IsAccessible.{w}] :
    F.cofibrantReplacement.IsAccessible.{w} := by
  let _ : (Arrow.initialMap (C := C)).IsAccessible.{w} := Arrow.initialMap_isAccessible
  change (Arrow.initialMap ⋙ F.Z).IsAccessible.{w}
  infer_instance

/-- Fibrant replacement is accessible when the middle-object functor is accessible. -/
lemma fibrantReplacement_isAccessible [HasTerminal C] [F.Z.IsAccessible.{w}] :
    F.fibrantReplacement.IsAccessible.{w} := by
  let _ : (Arrow.terminalMap (C := C)).IsAccessible.{w} := Arrow.terminalMap_isAccessible
  change (Arrow.terminalMap ⋙ F.Z).IsAccessible.{w}
  infer_instance

end MorphismProperty.FunctorialFactorizationData

end CategoryTheory

namespace HomotopicalAlgebra.IsAccessibleModel

open CategoryTheory Limits MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The cofibration/trivial-fibration factorization of an accessible model category has accessible
factor endofunctors and accessible cofibrant replacement. -/
theorem exists_cofibrations_accessibleFactorization (h : IsAccessibleModel.{w} C) :
    ∃ fd : (cofibrations C).FunctorialFactorizationData (trivialFibrations C),
      fd.lFun.IsAccessible.{w} ∧ fd.rFun.IsAccessible.{w} ∧
        fd.cofibrantReplacement.IsAccessible.{w} := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  obtain ⟨fd, hfd⟩ := h.exists_cofibrations
  let _ : fd.Z.IsAccessible.{w} := hfd
  exact ⟨fd, fd.lFun_isAccessible, fd.rFun_isAccessible, fd.cofibrantReplacement_isAccessible⟩

/-- The trivial-cofibration/fibration factorization of an accessible model category has accessible
factor endofunctors and accessible fibrant replacement. -/
theorem exists_trivialCofibrations_accessibleFactorization (h : IsAccessibleModel.{w} C) :
    ∃ fd : (trivialCofibrations C).FunctorialFactorizationData (fibrations C),
      fd.lFun.IsAccessible.{w} ∧ fd.rFun.IsAccessible.{w} ∧
        fd.fibrantReplacement.IsAccessible.{w} := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  obtain ⟨fd, hfd⟩ := h.exists_trivialCofibrations
  let _ : fd.Z.IsAccessible.{w} := hfd
  exact ⟨fd, fd.lFun_isAccessible, fd.rFun_isAccessible, fd.fibrantReplacement_isAccessible⟩

end HomotopicalAlgebra.IsAccessibleModel
