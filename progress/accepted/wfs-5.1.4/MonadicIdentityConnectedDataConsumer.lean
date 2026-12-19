import MonadicIdentityConnectedData

namespace CategoryTheory.Monad

open CategoryTheory

universe v u w z
variable {C : Type u} [Category.{v} C] {D : Type z} [Category.{w} D]
  {R : D ⥤ Arrow C} {F : Arrow C ⥤ D} (adj : F ⊣ R)
  (cells : RawCodomainCells adj) (inverse : StrictEMInverse adj)

noncomputable example : IdentityConnectedData adj.toMonad :=
  identityConnectedData adj cells inverse

example {X Y : C} (f : X ⟶ Y) :
    ((identityConnectedData adj cells inverse).identityMap f).f =
      (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y)) :=
  (identityConnectedData adj cells inverse).identityMap_f f

example (a : adj.toMonad.Algebra) :
    ((identityConnectedData adj cells inverse).connected a).f =
      (Arrow.homMk a.A.hom (𝟙 a.A.right) (by simp) :
        a.A ⟶ Arrow.mk (𝟙 a.A.right)) :=
  (identityConnectedData adj cells inverse).connected_f a

example (f : Arrow C) :
    (((identityConnectedData adj cells inverse).normalizedMonad : Arrow C ⥤ Arrow C).obj f).right =
      f.right :=
  (identityConnectedData adj cells inverse).normalizedMonad_toFunctor_obj_right f

#print axioms RawCodomainCells.normalizedIdentityAlgebraOn
#print axioms RawCodomainCells.normalizedConnected
#print axioms normalizedConnectedViaInverse_f
#print axioms identityConnectedData

end CategoryTheory.Monad
