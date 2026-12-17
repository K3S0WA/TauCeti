import TauCeti.CategoryTheory.MorphismProperty.Realization

open CategoryTheory

namespace WfsRealizationDownstream

open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C]

/-- The identity-left factorization for the genuine WFS of isomorphisms and all maps. -/
def isoIdentityLeft : FunctorialFactorizationData (MorphismProperty.isomorphisms C) ⊤ where
  Z := Arrow.leftFunc
  i := 𝟙 Arrow.leftFunc
  p := Arrow.leftToRight
  fac := by simp
  hi _ := inferInstance
  hp _ := trivial

/-- Isomorphisms and all maps form a WFS, realized by `isoIdentityLeft`. -/
theorem isWeakFactorizationSystem_isomorphisms_top :
    IsWeakFactorizationSystem (MorphismProperty.isomorphisms C) ⊤ := by
  let _ : HasFunctorialFactorization (MorphismProperty.isomorphisms C) ⊤ :=
    ⟨⟨isoIdentityLeft⟩⟩
  let _ : (⊤ : MorphismProperty C).IsStableUnderRetracts := ⟨fun _ _ => trivial⟩
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  let _ := hi
  infer_instance

/-- A non-identity map used to make the concrete factor objects visible. -/
def boolUnitArrow : Arrow (Type 0) :=
  Arrow.mk (↾fun _ : Bool ↦ PUnit.unit)

/-- The test WFS instance is local to this downstream file and was proved above. -/
local instance : IsWeakFactorizationSystem (MorphismProperty.isomorphisms (Type 0)) ⊤ :=
  isWeakFactorizationSystem_isomorphisms_top

/-- The concrete first factor is the identity on `Bool`, not an empty or vacuous class witness. -/
example : ((isoIdentityLeft (C := Type 0)).lFun.obj boolUnitArrow).hom = 𝟙 Bool := rfl

/-- The middle object of the concrete first factor is `Bool`. -/
example : ((isoIdentityLeft (C := Type 0)).lFun.obj boolUnitArrow).right = Bool := rfl

/-- The concrete second factor is the original non-identity map `Bool ⟶ PUnit`. -/
example : ((isoIdentityLeft (C := Type 0)).rFun.obj boolUnitArrow).hom = boolUnitArrow.hom :=
  rfl

/-- The middle object of the concrete second factor is `Bool`. -/
example : ((isoIdentityLeft (C := Type 0)).rFun.obj boolUnitArrow).left = Bool := rfl

/-- The WFS-induced coalgebra is on the specified concrete first-factor object. -/
example :
    (firstFactorCoalgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow).obj =
      (isoIdentityLeft (C := Type 0)).lFun.obj boolUnitArrow :=
  firstFactorCoalgebra_obj _ _

/-- The WFS-induced algebra is on the specified concrete second-factor object. -/
example :
    (secondFactorAlgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow).obj =
      (isoIdentityLeft (C := Type 0)).rFun.obj boolUnitArrow :=
  secondFactorAlgebra_obj _ _

/-- Both exact-object existential conditions are inhabited by the genuine range-free example. -/
example : HasFirstFactorCoalgebra (isoIdentityLeft (C := Type 0)) ∧
    HasSecondFactorAlgebra (isoIdentityLeft (C := Type 0)) :=
  ⟨hasFirstFactorCoalgebra_of_wfs _, hasSecondFactorAlgebra_of_wfs _⟩

/-- The public structured-lift computation works from this ordinary import. -/
example :
    (structuredLift (isoIdentityLeft (C := Type 0))
      (firstFactorCoalgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow)
      (secondFactorAlgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow)
      ((isoIdentityLeft (C := Type 0)).copoint.app boolUnitArrow)).l =
    (firstFactorCoalgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow).str.right ≫
      (isoIdentityLeft (C := Type 0)).Z.map
        ((isoIdentityLeft (C := Type 0)).copoint.app boolUnitArrow) ≫
      (secondFactorAlgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow).str.left :=
  structuredLift_l _ _ _ _

/-- The public structured-lift left triangle also typechecks with the concrete factors. -/
example :
    ((firstFactorCoalgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow).obj.hom ≫
      (structuredLift (isoIdentityLeft (C := Type 0))
        (firstFactorCoalgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow)
        (secondFactorAlgebra (isoIdentityLeft (C := Type 0)) boolUnitArrow)
        ((isoIdentityLeft (C := Type 0)).copoint.app boolUnitArrow)).l) =
      ((isoIdentityLeft (C := Type 0)).copoint.app boolUnitArrow).left :=
  structuredLift_fac_left _ _ _ _

/-- The identity-left factorization with both enclosing properties enlarged to all maps. -/
def topIdentityLeft : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤ where
  Z := Arrow.leftFunc
  i := 𝟙 Arrow.leftFunc
  p := Arrow.leftToRight
  fac := by simp
  hi _ := trivial
  hp _ := trivial

/-- Enlarging the enclosing properties does not change the identity first-factor structures. -/
theorem hasFirstFactorCoalgebra_topIdentityLeft :
    HasFirstFactorCoalgebra (topIdentityLeft (C := C)) := by
  intro f
  refine ⟨{ obj := (topIdentityLeft (C := C)).lFun.obj f
            str := 𝟙 _
            counit := ?_ }, rfl⟩
  apply Arrow.hom_ext
  · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
    exact Category.comp_id _
  · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
    exact Category.comp_id _

/-- Enlarging the enclosing properties does not change the identity second-factor structures. -/
theorem hasSecondFactorAlgebra_topIdentityLeft :
    HasSecondFactorAlgebra (topIdentityLeft (C := C)) := by
  intro f
  refine ⟨{ obj := (topIdentityLeft (C := C)).rFun.obj f
            str := 𝟙 _
            unit := ?_ }, rfl⟩
  apply Arrow.hom_ext
  · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
    exact Category.comp_id _
  · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
    exact Category.comp_id _

/-- The pair of all maps is not a WFS on `Type`, as `Empty ⟶ Bool` has no self-lift. -/
theorem not_isWeakFactorizationSystem_top_top_type :
    ¬ IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ := by
  intro h
  let _ := h
  let f : (Empty : Type 0) ⟶ (Bool : Type 0) := ↾fun x : Empty ↦ x.elim
  have hf : (⊤ : MorphismProperty (Type 0)).llp f := by
    rw [llp_eq_of_wfs (⊤ : MorphismProperty (Type 0)) ⊤]
    trivial
  let _ : HasLiftingProperty f f := hf f trivial
  let sq : CommSq (𝟙 (Empty : Type 0)) f f (𝟙 (Bool : Type 0)) := ⟨by simp⟩
  exact sq.lift true |>.elim

/-- The requested equivalence is false for arbitrary enclosing classes, even with both
exact-object structure conditions and without any empty-class vacuity. -/
theorem literal_equivalence_is_false :
    ¬ (IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ ↔
      HasFirstFactorCoalgebra (topIdentityLeft (C := Type 0)) ∧
        HasSecondFactorAlgebra (topIdentityLeft (C := Type 0))) := by
  intro h
  exact not_isWeakFactorizationSystem_top_top_type
    (h.mpr ⟨hasFirstFactorCoalgebra_topIdentityLeft, hasSecondFactorAlgebra_topIdentityLeft⟩)

end WfsRealizationDownstream
