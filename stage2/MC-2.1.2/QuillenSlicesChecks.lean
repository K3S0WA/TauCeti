import TauCeti.AlgebraicTopology.ModelCategory.Quillen
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Quillen adjunctions on slice categories

The slice adjunctions are the concrete adjunctions `Over.postAdjunctionRight`,
`Under.postAdjunctionLeft`, and `Under.mapPushoutAdj` from Mathlib.  The model structures
on slices are `HomotopicalAlgebra.ModelCategory.over` and
`HomotopicalAlgebra.ModelCategory.under`.
-/

open CategoryTheory MorphismProperty

universe v v' u u'

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- Postcomposition by a left Quillen functor is left Quillen on over categories. -/
lemma IsLeftQuillen.overPost {F : C ⥤ D} (hF : IsLeftQuillen F) (X : C) :
    IsLeftQuillen (Over.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    exact hF.cofibrations_le f.left hf
  · intro A B f hf
    exact hF.trivialCofibrations_le f.left hf

/-- Postcomposition by a left Quillen functor is left Quillen on under categories. -/
lemma IsLeftQuillen.underPost {F : C ⥤ D} (hF : IsLeftQuillen F) (X : C) :
    IsLeftQuillen (Under.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    exact hF.cofibrations_le f.right hf
  · intro A B f hf
    exact hF.trivialCofibrations_le f.right hf

/-- Postcomposition by a right Quillen functor is right Quillen on over categories. -/
lemma IsRightQuillen.overPost {G : D ⥤ C} (hG : IsRightQuillen G) (Y : D) :
    IsRightQuillen (Over.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    exact hG.fibrations_le f.left hf
  · intro A B f hf
    exact hG.trivialFibrations_le f.left hf

/-- Postcomposition by a right Quillen functor is right Quillen on under categories. -/
lemma IsRightQuillen.underPost {G : D ⥤ C} (hG : IsRightQuillen G) (Y : D) :
    IsRightQuillen (Under.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    exact hG.fibrations_le f.right hf
  · intro A B f hf
    exact hG.trivialFibrations_le f.right hf

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- The over-category adjunction induced at `Y : D` by a Quillen adjunction.
Its left adjoint sends `f : A ⟶ G.obj Y` to
`F.map f ≫ adj.counit.app Y`; its right adjoint is `Over.post G`. -/
lemma isQuillen_overPostAdjunctionRight (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Over.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  rw [isQuillen_iff_isRightQuillen]
  exact adj.isRightQuillen.overPost Y

/-- The under-category adjunction induced at `X : C` by a Quillen adjunction.
Its left adjoint is `Under.post F`; its right adjoint sends `g : F.obj X ⟶ B` to
`adj.unit.app X ≫ G.map g`. -/
lemma isQuillen_underPostAdjunctionLeft (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Under.postAdjunctionLeft (Y := X) adj).IsQuillen := by
  rw [isQuillen_iff_isLeftQuillen]
  exact adj.isLeftQuillen.underPost X

end CategoryTheory.Adjunction

namespace CategoryTheory.Under

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Changing the base of an under category by precomposition preserves fibrations and
trivial fibrations. -/
lemma isRightQuillen_map {X X' : C} (x : X ⟶ X') :
    IsRightQuillen (Under.map x) := by
  apply IsRightQuillen.of
  -- Both fields hold definitionally: `Under.map` is the identity on underlying right
  -- morphisms, and both properties on an under category are defined on those morphisms.
  · intro A B f hf
    exact hf
  · intro A B f hf
    exact hf

/-- For every morphism `x : X ⟶ X'` in a model category, pushout along `x` and
precomposition with `x` form a Quillen adjunction between `Under X` and `Under X'`. -/
lemma isQuillen_mapPushoutAdj {X X' : C} (x : X ⟶ X') :
    (Under.mapPushoutAdj x).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  exact isRightQuillen_map x

end CategoryTheory.Under


section ConcreteWitness

open CategoryTheory MorphismProperty HomotopicalAlgebra

local instance : CategoryWithFibrations (Discrete PUnit) where
  fibrations := isomorphisms _

local instance : CategoryWithCofibrations (Discrete PUnit) where
  cofibrations := isomorphisms _

local instance : CategoryWithWeakEquivalences (Discrete PUnit) where
  weakEquivalences := isomorphisms _

/-- The discrete one-object category with every class equal to the isomorphisms is a model
category. This local instance is only a non-vacuity witness. -/
local instance : ModelCategory (Discrete PUnit) where
  categoryWithFibrations := inferInstance
  categoryWithCofibrations := inferInstance
  categoryWithWeakEquivalences := inferInstance
  cm2 := by change (isomorphisms _).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (isomorphisms _).IsStableUnderRetracts; infer_instance
  cm3b := by change (isomorphisms _).IsStableUnderRetracts; infer_instance
  cm3c := by change (isomorphisms _).IsStableUnderRetracts; infer_instance
  cm4a i p _ _ _ := by infer_instance
  cm4b i p _ _ _ := by infer_instance
  cm5a := ⟨fun {_ _} f => ⟨{
    Z := _
    i := 𝟙 _
    p := f
    hi := ⟨by change IsIso (𝟙 _); infer_instance, by change IsIso (𝟙 _); infer_instance⟩
    hp := by change IsIso f; infer_instance }⟩⟩
  cm5b := ⟨fun {_ _} f => ⟨{
    Z := _
    i := 𝟙 _
    p := f
    hi := by change IsIso (𝟙 _); infer_instance
    hp := ⟨by change IsIso f; infer_instance, by change IsIso f; infer_instance⟩ }⟩⟩

example : (Under.mapPushoutAdj (𝟙 (Discrete.mk PUnit.unit))).IsQuillen :=
  Under.isQuillen_mapPushoutAdj _

example : IsLeftQuillen (Under.pushout (𝟙 (Discrete.mk PUnit.unit))) := by
  let _ : (Under.mapPushoutAdj (𝟙 (Discrete.mk PUnit.unit))).IsQuillen :=
    Under.isQuillen_mapPushoutAdj _
  exact (Under.mapPushoutAdj _).isLeftQuillen

example : (Over.postAdjunctionRight (Y := Discrete.mk PUnit.unit)
    (Adjunction.id (C := Discrete PUnit))).IsQuillen := by
  let _ : IsLeftQuillen (𝟭 (Discrete PUnit)) :=
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }
  exact Adjunction.isQuillen_overPostAdjunctionRight _ _

example : (Under.postAdjunctionLeft (Y := Discrete.mk PUnit.unit)
    (Adjunction.id (C := Discrete PUnit))).IsQuillen := by
  let _ : IsLeftQuillen (𝟭 (Discrete PUnit)) :=
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }
  exact Adjunction.isQuillen_underPostAdjunctionLeft _ _

end ConcreteWitness

#print axioms HomotopicalAlgebra.IsLeftQuillen.overPost
#print axioms HomotopicalAlgebra.IsLeftQuillen.underPost
#print axioms HomotopicalAlgebra.IsRightQuillen.overPost
#print axioms HomotopicalAlgebra.IsRightQuillen.underPost
#print axioms CategoryTheory.Adjunction.isQuillen_overPostAdjunctionRight
#print axioms CategoryTheory.Adjunction.isQuillen_underPostAdjunctionLeft
#print axioms CategoryTheory.Under.isRightQuillen_map
#print axioms CategoryTheory.Under.isQuillen_mapPushoutAdj
