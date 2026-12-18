import TauCeti.CategoryTheory.MorphismProperty.Accessible

open CategoryTheory

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

#check @IsAccessibleWFS
#print IsAccessibleWFS
#check IsAccessibleWFS.mk
#check IsAccessibleWFS.of
#check IsAccessibleWFS.isLocallyPresentable
#check IsAccessibleWFS.isWeakFactorizationSystem
#check IsAccessibleWFS.exists_functorialFactorizationData
#check IsAccessibleWFS.functorialFactorizationData
#check IsAccessibleWFS.functorialFactorizationData_Z_isAccessible
#check IsAccessibleWFS.factorizationData

example :
    IsAccessibleWFS.{w} L R =
      (IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
        ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}) :=
  rfl

example (h : IsAccessibleWFS.{w} L R) :
    h.functorialFactorizationData.Z.IsAccessible.{w} :=
  h.functorialFactorizationData_Z_isAccessible

example (h : IsAccessibleWFS.{w} L R) {X Y : C} (f : X ⟶ Y) :
    (h.factorizationData f).i ≫ (h.factorizationData f).p = f :=
  (h.factorizationData f).fac

example (h : IsAccessibleWFS.{w} L R) {X Y : C} (f : X ⟶ Y) :
    L (h.factorizationData f).i :=
  (h.factorizationData f).hi

example (h : IsAccessibleWFS.{w} L R) {X Y : C} (f : X ⟶ Y) :
    R (h.factorizationData f).p :=
  (h.factorizationData f).hp

/-- A concrete nonidentity map used to check the actual identity-left factor arrows. -/
def boolUnitArrow : Arrow (Type 0) :=
  Arrow.mk (↾fun _ : Bool ↦ (PUnit.unit : PUnit))

example : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤ :=
  isAccessibleWFS_isomorphisms_top

example : (isomorphismsTopFactorizationData (C := Type 0)).Z.IsAccessible.{0} :=
  isomorphismsTopFactorizationData_Z_isAccessible

example :
    (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).Z = Bool :=
  rfl

example :
    (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).i = 𝟙 Bool :=
  rfl

example :
    (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).p =
      boolUnitArrow.hom :=
  rfl

example :
    (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).i ≫
      (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).p =
        boolUnitArrow.hom :=
  (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).fac

example :
    (isomorphisms (Type 0))
      (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).i :=
  (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).hi

example :
    (⊤ : MorphismProperty (Type 0))
      (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).p :=
  (isomorphismsTopFactorizationData.factorizationData boolUnitArrow.hom).hp

#print axioms IsAccessibleWFS
#print axioms IsAccessibleWFS.mk
#print axioms IsAccessibleWFS.of
#print axioms IsAccessibleWFS.isLocallyPresentable
#print axioms IsAccessibleWFS.isWeakFactorizationSystem
#print axioms IsAccessibleWFS.exists_functorialFactorizationData
#print axioms IsAccessibleWFS.functorialFactorizationData
#print axioms IsAccessibleWFS.functorialFactorizationData_Z_isAccessible
#print axioms IsAccessibleWFS.factorizationData
#print axioms isomorphismsTopFactorizationData
#print axioms isomorphismsTopFactorizationData_Z
#print axioms isomorphismsTopFactorizationData_i_app
#print axioms isomorphismsTopFactorizationData_p_app
#print axioms isWeakFactorizationSystem_isomorphisms_top
#print axioms isomorphismsTopFactorizationData_Z_isAccessible
#print axioms isAccessibleWFS_isomorphisms_top

end CategoryTheory.MorphismProperty
