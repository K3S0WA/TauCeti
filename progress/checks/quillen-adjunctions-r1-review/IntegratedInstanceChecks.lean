/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen

/-!
# Ordinary-import consumers for the new-pin Quillen branch

This verifier-only file checks the actual candidate module, not a duplicate of its declarations.
-/
public section

section SliceInstanceChecks

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D]

example {F : C ⥤ D} [IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Over.post (X := X) F) := inferInstance

example {F : C ⥤ D} [IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Under.post (X := X) F) := inferInstance

example {G : D ⥤ C} [IsRightQuillen G] (Y : D) :
    IsRightQuillen (Over.post (X := Y) G) := inferInstance

example {G : D ⥤ C} [IsRightQuillen G] (Y : D) :
    IsRightQuillen (Under.post (X := Y) G) := inferInstance

example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Over.postAdjunctionRight (Y := Y) adj).IsQuillen := inferInstance

example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Over.postAdjunctionLeft (X := X) adj).IsQuillen := inferInstance

example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Under.postAdjunctionLeft (Y := X) adj).IsQuillen := inferInstance

example {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Under.postAdjunctionRight (Y := Y) adj).IsQuillen := inferInstance

example {X X' : C} (x : X ⟶ X') : IsLeftQuillen (Over.map x) := inferInstance

example {X X' : C} (x : X ⟶ X') : (Over.mapPullbackAdj x).IsQuillen := inferInstance

example {X X' : C} (x : X ⟶ X') : IsRightQuillen (Under.map x) := inferInstance

example {X X' : C} (x : X ⟶ X') : (Under.mapPushoutAdj x).IsQuillen := inferInstance

#print axioms HomotopicalAlgebra.IsLeftQuillen.overPost
#print axioms HomotopicalAlgebra.IsLeftQuillen.underPost
#print axioms HomotopicalAlgebra.IsRightQuillen.overPost
#print axioms HomotopicalAlgebra.IsRightQuillen.underPost
#print axioms CategoryTheory.Adjunction.isQuillen_overPostAdjunctionRight
#print axioms CategoryTheory.Adjunction.isQuillen_overPostAdjunctionLeft
#print axioms CategoryTheory.Adjunction.isQuillen_underPostAdjunctionLeft
#print axioms CategoryTheory.Adjunction.isQuillen_underPostAdjunctionRight
#print axioms CategoryTheory.Over.isLeftQuillen_map
#print axioms CategoryTheory.Over.isQuillen_mapPullbackAdj
#print axioms CategoryTheory.Under.isRightQuillen_map
#print axioms CategoryTheory.Under.isQuillen_mapPushoutAdj

end SliceInstanceChecks
