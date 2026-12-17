import TauCeti.CategoryTheory.MorphismProperty.Factorization

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

example {f g : Arrow C} (φ : f ⟶ g) : ((lFun F).map φ).right = F.Z.map φ := by
  rw [F.lFun_map_right]

example {f g : Arrow C} (φ : f ⟶ g) : ((rFun F).map φ).left = F.Z.map φ := by
  rw [F.rFun_map_left]

example (f : Arrow C) : ((copoint F).app f).right = F.p.app f := by
  rw [F.copoint_app_right]

example (f : Arrow C) : ((point F).app f).left = F.i.app f := by
  rw [F.point_app_left]

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
