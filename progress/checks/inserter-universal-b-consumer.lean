import TauCeti.CategoryTheory.Inserter.UniversalProperty

namespace CategoryTheory.Inserter

open CategoryTheory _root_.CategoryTheory.Functor

variable {C D X : Type*} [Category* C] [Category* D] [Category* X]

def consumer_universalProperty (F G : C ⥤ D) :
    Cone F G X ≌ (X ⥤ Inserter F G) :=
  universalProperty F G

theorem consumer_lift_map_comm (F G : C ⥤ D) (E : Cone F G X)
    {x y : X} (f : x ⟶ y) :
    F.map (E.obj.map f) ≫ E.hom.app y = E.hom.app x ≫ G.map (E.obj.map f) := by
  exact ((lift F G E).map f).comm

theorem consumer_liftFunctor_map_comm (F G : C ⥤ D) {E E' : Cone F G X}
    (α : E ⟶ E') (x : X) :
    F.map (α.hom.app x) ≫ E'.hom.app x = E.hom.app x ≫ G.map (α.hom.app x) := by
  exact (((liftFunctor F G).map α).app x).comm

theorem consumer_unit_naturality (F G : C ⥤ D) {E E' : Cone F G X} (α : E ⟶ E') :
    α ≫ (unitIso F G).hom.app E' =
      (unitIso F G).hom.app E ≫
        (toConeFunctor F G).map ((liftFunctor F G).map α) := by
  exact (unitIso F G).hom.naturality α

theorem consumer_counit_naturality (F G : C ⥤ D) {J J' : X ⥤ Inserter F G}
    (α : J ⟶ J') :
    (liftFunctor F G).map ((toConeFunctor F G).map α) ≫ (counitIso F G).hom.app J' =
      (counitIso F G).hom.app J ≫ α := by
  exact (counitIso F G).hom.naturality α

theorem consumer_unitApp_hom (F G : C ⥤ D) (E : Cone F G X) (x : X) :
    (unitApp F G E).hom.hom.app x = 𝟙 (E.obj.obj x) := by
  rfl

theorem consumer_counitApp_hom (F G : C ⥤ D) (J : X ⥤ Inserter F G) (x : X) :
    ((counitApp F G J).hom.app x).hom = 𝟙 (J.obj x).obj := by
  rfl

theorem consumer_counitApp_naturality (F G : C ⥤ D) (J : X ⥤ Inserter F G)
    {x y : X} (f : x ⟶ y) :
    (lift F G (toCone F G J)).map f ≫ (counitApp F G J).hom.app y =
      (counitApp F G J).hom.app x ≫ J.map f := by
  exact (counitApp F G J).hom.naturality f

theorem consumer_inverse_obj (F G : C ⥤ D) (J : X ⥤ Inserter F G) :
    ((universalProperty F G).inverse.obj J).obj = J ⋙ proj F G :=
  rfl

theorem consumer_inverse_hom (F G : C ⥤ D) (J : X ⥤ Inserter F G) (x : X) :
    ((universalProperty F G).inverse.obj J).hom.app x = (J.obj x).hom :=
  rfl

end CategoryTheory.Inserter

#print axioms CategoryTheory.Inserter.universalProperty
#print axioms CategoryTheory.Inserter.consumer_lift_map_comm
#print axioms CategoryTheory.Inserter.consumer_liftFunctor_map_comm
#print axioms CategoryTheory.Inserter.consumer_unit_naturality
#print axioms CategoryTheory.Inserter.consumer_counit_naturality
#print axioms CategoryTheory.Inserter.consumer_counitApp_naturality
