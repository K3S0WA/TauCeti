/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Latching data for diagrams indexed by a well-order

This file sets up latching cocones and relative latching pushouts. The universal-property
presentation is used in the transfinite constructions; canonical chosen colimits are also
provided for the final statements.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J]

/-- The restriction of a diagram to the elements strictly below `t`. -/
abbrev diagramPrefix (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=
  (Set.principalSegIio t).monotone.functor ⋙ X

/-- A cocone over the strict diagramPrefix, together with its comparison map to the value at `t`. -/
structure Latching (X : J ⥤ C) (t : J) where
  /-- The diagramPrefix cocone. -/
  cocone : Cocone (diagramPrefix X t)
  /-- The cocone is a colimit. -/
  isColimit : IsColimit cocone
  /-- The comparison map to the value at `t`. -/
  map : cocone.pt ⟶ X.obj t
  /-- The comparison map restricts to the structure maps of the diagram. -/
  fac (s : Set.Iio t) : cocone.ι.app s ≫ map = X.map (homOfLE s.property.le)

namespace Latching

variable {X : J ⥤ C} {t : J}

/-- The canonical latching cocone and map, using the chosen colimit. -/
noncomputable def canonical [HasColimit (diagramPrefix X t)] : Latching X t where
  cocone := colimit.cocone (diagramPrefix X t)
  isColimit := colimit.isColimit _
  map := colimit.desc (diagramPrefix X t) ((Set.principalSegIio t).cocone X)
  fac _ := colimit.ι_desc _ _

/-- Any two latching maps differ by the canonical isomorphism of their sources. -/
def iso (l₁ l₂ : Latching X t) : l₁.cocone.pt ≅ l₂.cocone.pt :=
  l₁.isColimit.coconePointUniqueUpToIso l₂.isColimit

@[reassoc]
lemma iso_hom_map (l₁ l₂ : Latching X t) :
    (iso l₁ l₂).hom ≫ l₂.map = l₁.map := by
  apply l₁.isColimit.hom_ext
  intro s
  rw [iso, IsColimit.comp_coconePointUniqueUpToIso_hom_assoc,
    l₂.fac, l₁.fac]

lemma map_mem_iff (I : MorphismProperty C) [I.RespectsIso]
    (l₁ l₂ : Latching X t) : I l₁.map ↔ I l₂.map := by
  rw [← iso_hom_map l₁ l₂]
  exact I.cancel_left_of_respectsIso _ _

/-- A colimit of pointwise initial objects is initial. -/
def isInitialCoconePt (l : Latching X t)
    (h : ∀ s : Set.Iio t, IsInitial (X.obj s.val)) : IsInitial l.cocone.pt :=
  IsInitial.ofUniqueHom
    (fun Z ↦ l.isColimit.desc (Cocone.mk Z
      { app := fun s ↦ (h s).to Z
        naturality := by intros; apply (h _).hom_ext }))
    (fun Z f ↦ l.isColimit.hom_ext (fun s ↦ (h s).hom_ext _ _))

end Latching

/-- Relative latching data for a natural transformation at one index. -/
structure RelativeLatchingData {X Y : J ⥤ C} (φ : X ⟶ Y) (t : J) where
  /-- Latching data for the source. -/
  source : Latching X t
  /-- Latching data for the target. -/
  target : Latching Y t
  /-- The induced map of latching objects. -/
  map : source.cocone.pt ⟶ target.cocone.pt
  /-- Compatibility of the induced map with the diagramPrefix cocones. -/
  map_ι (s : Set.Iio t) : source.cocone.ι.app s ≫ map =
    φ.app s.val ≫ target.cocone.ι.app s
  /-- The object of the relative latching pushout. -/
  P : C
  /-- The inclusion of the source value. -/
  inl : X.obj t ⟶ P
  /-- The inclusion of the target latching object. -/
  inr : target.cocone.pt ⟶ P
  /-- The relative latching square is a pushout. -/
  isPushout : IsPushout source.map map inl inr
  /-- The corner map to the target value. -/
  corner : P ⟶ Y.obj t
  /-- The source-value inclusion followed by the corner is the component of `φ`. -/
  inl_corner : inl ≫ corner = φ.app t
  /-- The latching inclusion followed by the corner is the target latching map. -/
  inr_corner : inr ≫ corner = target.map

/-- The chosen latching object. -/
noncomputable abbrev latchingObj (X : J ⥤ C) (t : J)
    [HasColimit (diagramPrefix X t)] : C :=
  colimit (diagramPrefix X t)

/-- The chosen latching map from the strict-prefix colimit to the value at `t`. -/
noncomputable abbrev latchingMap (X : J ⥤ C) (t : J)
    [HasColimit (diagramPrefix X t)] : latchingObj X t ⟶ X.obj t :=
  colimit.desc (diagramPrefix X t) ((Set.principalSegIio t).cocone X)

lemma canonical_map_eq_latchingMap (X : J ⥤ C) (t : J)
    [HasColimit (diagramPrefix X t)] :
    (Latching.canonical (X := X) (t := t)).map = latchingMap X t := rfl

@[reassoc]
lemma latchingMap_ι (X : J ⥤ C) (t : J) [HasColimit (diagramPrefix X t)]
    (s : Set.Iio t) :
    colimit.ι (diagramPrefix X t) s ≫ latchingMap X t =
      X.map (homOfLE s.property.le) := by
  apply colimit.ι_desc

/-- The map of chosen latching objects induced by a natural transformation. -/
noncomputable abbrev latchingObjMap {X Y : J ⥤ C} (φ : X ⟶ Y) (t : J)
    [HasColimit (diagramPrefix X t)] [HasColimit (diagramPrefix Y t)] :
    latchingObj X t ⟶ latchingObj Y t :=
  colimMap (Functor.whiskerLeft (Set.principalSegIio t).monotone.functor φ)

@[reassoc]
lemma latchingObjMap_ι {X Y : J ⥤ C} (φ : X ⟶ Y) (t : J)
    [HasColimit (diagramPrefix X t)] [HasColimit (diagramPrefix Y t)]
    (s : Set.Iio t) :
    colimit.ι (diagramPrefix X t) s ≫ latchingObjMap φ t =
      φ.app s.val ≫ colimit.ι (diagramPrefix Y t) s := by
  apply ι_colimMap

/-- The latching construction as a functor to the arrow category. -/
noncomputable def latchingArrowFunctor (t : J)
    [HasColimitsOfShape (Set.Iio t) C] : (J ⥤ C) ⥤ Arrow C where
  obj X := Arrow.mk (latchingMap X t)
  map {X Y} φ := Arrow.homMk (latchingObjMap φ t) (φ.app t) (by
    apply colimit.hom_ext
    intro s
    simp only [Arrow.mk_hom]
    simp only [latchingObjMap, latchingMap]
    rw [← Category.assoc, ι_colimMap, Category.assoc, colimit.ι_desc,
      ← Category.assoc, colimit.ι_desc]
    exact (φ.naturality (homOfLE s.property.le)).symm)
  map_id X := by
    apply Arrow.hom_ext
    · apply colimit.hom_ext
      intro s
      simp only [Arrow.homMk_left, Arrow.id_left]
      rw [ι_colimMap]
      simp
    · rfl
  map_comp {X Y Z} φ ψ := by
    apply Arrow.hom_ext
    · apply colimit.hom_ext
      intro s
      simp only [Arrow.homMk_left, Arrow.comp_left]
      rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap]
      simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Category.assoc]
    · rfl


/-- A map is relative for `I` when all its relative latching corner maps can be chosen in `I`. -/
def Relative (I : MorphismProperty C) {X Y : J ⥤ C} (φ : X ⟶ Y) : Prop :=
  ∀ t, ∃ d : RelativeLatchingData φ t, I d.corner

end HomotopicalAlgebra.Projective.WellOrder
