import Mathlib.CategoryTheory.MorphismProperty.Factorization

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

def lFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.i.app f)
  map φ := Arrow.homMk φ.left (F.Z.map φ) (F.i.naturality φ)
  map_id _ := by sorry
  map_comp _ _ := by sorry

def rFun : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (F.p.app f)
  map φ := Arrow.homMk (F.Z.map φ) φ.right (F.p.naturality φ)
  map_id _ := by sorry
  map_comp _ _ := by sorry

def copoint : lFun F ⟶ 𝟭 (Arrow C) where
  app f := Arrow.homMk (𝟙 f.left) (F.p.app f) (by sorry)
  naturality _ _ _ := by sorry

def point : 𝟭 (Arrow C) ⟶ rFun F where
  app f := Arrow.homMk (F.i.app f) (𝟙 f.right) (by sorry)
  naturality _ _ _ := by sorry

lemma lFun_obj_hom (f : Arrow C) : ((lFun F).obj f).hom = F.i.app f := by sorry
lemma lFun_map_left {f g : Arrow C} (φ : f ⟶ g) : ((lFun F).map φ).left = φ.left := by sorry
lemma lFun_map_right {f g : Arrow C} (φ : f ⟶ g) :
    ((lFun F).map φ).right = F.Z.map φ := by sorry
lemma rFun_obj_hom (f : Arrow C) : ((rFun F).obj f).hom = F.p.app f := by sorry
lemma rFun_map_left {f g : Arrow C} (φ : f ⟶ g) :
    ((rFun F).map φ).left = F.Z.map φ := by sorry
lemma rFun_map_right {f g : Arrow C} (φ : f ⟶ g) : ((rFun F).map φ).right = φ.right := by sorry
lemma copoint_app_left (f : Arrow C) : ((copoint F).app f).left = 𝟙 f.left := by sorry
lemma copoint_app_right (f : Arrow C) : ((copoint F).app f).right = F.p.app f := by sorry
lemma point_app_left (f : Arrow C) : ((point F).app f).left = F.i.app f := by sorry
lemma point_app_right (f : Arrow C) : ((point F).app f).right = 𝟙 f.right := by sorry

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
