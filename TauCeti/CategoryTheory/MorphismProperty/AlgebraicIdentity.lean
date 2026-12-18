/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Algebraic
public import TauCeti.CategoryTheory.MorphismProperty.Accessible

/-!
# The algebraic weak factorization system with identity left factors

For the factorization `f = 𝟙 _ ≫ f`, the first-factor endofunctor sends `f` to the identity on
its source and the second-factor endofunctor returns the underlying arrow. Explicit identity
squares therefore provide a comultiplication, a multiplication, and the comparison transformation.
The proofs below compute with these squares; they do not assert such formulas for an arbitrary
functorial factorization.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory FunctorialFactorizationData

universe w v u

variable {C : Type u} [Category.{v} C]

/-- Comultiplication for the identity-left factorization. Its component at `f : X ⟶ Y` is the
identity square on `𝟙 X`. This definition unfolds to identity left and right components. -/
@[expose]
def isomorphismsTopComultiplication :
    lFun (isomorphismsTopFactorizationData (C := C)) ⟶
      lFun (isomorphismsTopFactorizationData (C := C)) ⋙
        lFun (isomorphismsTopFactorizationData (C := C)) where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.left) (by simp)
  naturality f g φ := by
    ext <;> change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ <;> simp

/-- Multiplication for the identity-left factorization. Its component at `f : X ⟶ Y` is the
identity square on `f`. This definition unfolds to identity left and right components. -/
@[expose]
def isomorphismsTopMultiplication :
    rFun (isomorphismsTopFactorizationData (C := C)) ⋙
        rFun (isomorphismsTopFactorizationData (C := C)) ⟶
      rFun (isomorphismsTopFactorizationData (C := C)) where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by simp)
  naturality f g φ := by
    ext <;> change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ <;> simp

/-- The comparison transformation for the identity-left factorization. At `f : X ⟶ Y`, both its
source and target are the identity arrow on `X`, and its square has identity components. This
definition unfolds to identity left and right components. -/
@[expose]
def isomorphismsTopComparison :
    rFun (isomorphismsTopFactorizationData (C := C)) ⋙
        lFun (isomorphismsTopFactorizationData (C := C)) ⟶
      lFun (isomorphismsTopFactorizationData (C := C)) ⋙
        rFun (isomorphismsTopFactorizationData (C := C)) where
  app f := Arrow.homMk (𝟙 f.left) (𝟙 f.left) (by simp)
  naturality f g φ := by
    ext <;> change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ <;> simp

@[simp]
lemma isomorphismsTopComultiplication_app_left (f : Arrow C) :
    ((isomorphismsTopComultiplication (C := C)).app f).left = 𝟙 f.left :=
  rfl

@[simp]
lemma isomorphismsTopComultiplication_app_right (f : Arrow C) :
    ((isomorphismsTopComultiplication (C := C)).app f).right = 𝟙 f.left :=
  rfl

@[simp]
lemma isomorphismsTopMultiplication_app_left (f : Arrow C) :
    ((isomorphismsTopMultiplication (C := C)).app f).left = 𝟙 f.left :=
  rfl

@[simp]
lemma isomorphismsTopMultiplication_app_right (f : Arrow C) :
    ((isomorphismsTopMultiplication (C := C)).app f).right = 𝟙 f.right :=
  rfl

@[simp]
lemma isomorphismsTopComparison_app_left (f : Arrow C) :
    ((isomorphismsTopComparison (C := C)).app f).left = 𝟙 f.left :=
  rfl

@[simp]
lemma isomorphismsTopComparison_app_right (f : Arrow C) :
    ((isomorphismsTopComparison (C := C)).app f).right = 𝟙 f.left :=
  rfl

section RawLaws

local notation "F" => isomorphismsTopFactorizationData (C := C)
local notation "δ" => isomorphismsTopComultiplication (C := C)
local notation "μ" => isomorphismsTopMultiplication (C := C)
local notation "Δ" => isomorphismsTopComparison (C := C)

/-- The left counit equation for the explicit identity-left comultiplication. -/
lemma isomorphismsTop_left_counit (f : Arrow C) :
    (δ).app f ≫ (copoint F).app ((lFun F).obj f) = 𝟙 _ := by
  ext <;> simp

/-- The right counit equation for the explicit identity-left comultiplication. -/
lemma isomorphismsTop_right_counit (f : Arrow C) :
    (δ).app f ≫ (lFun F).map (X := (lFun F).obj f) (Y := f)
      ((copoint F).app f) = 𝟙 _ := by
  ext <;> simp

/-- Coassociativity of the explicit identity-left comultiplication. -/
lemma isomorphismsTop_coassoc (f : Arrow C) :
    (δ).app f ≫ (lFun F).map (X := (lFun F).obj f)
      (Y := (lFun F ⋙ lFun F).obj f) ((δ).app f) =
        (δ).app f ≫ (δ).app ((lFun F).obj f) := by
  ext <;> simp

/-- The left unit equation for the explicit identity-left multiplication. -/
lemma isomorphismsTop_left_unit (f : Arrow C) :
    (point F).app ((rFun F).obj f) ≫ (μ).app f = 𝟙 _ := by
  ext <;> simp

/-- The right unit equation for the explicit identity-left multiplication. -/
lemma isomorphismsTop_right_unit (f : Arrow C) :
    (rFun F).map ((point F).app f) ≫ (μ).app f = 𝟙 _ := by
  ext <;> simp

/-- Associativity of the explicit identity-left multiplication. -/
lemma isomorphismsTop_assoc (f : Arrow C) :
    (rFun F).map ((μ).app f) ≫ (μ).app f = (μ).app ((rFun F).obj f) ≫ (μ).app f := by
  ext <;> simp

/-- The left component of the comparison is the right component of comultiplication. -/
lemma isomorphismsTop_comparison_left (f : Arrow C) :
    ((Δ).app f).left = ((δ).app f).right := by
  rfl

/-- The right component of the comparison is the left component of multiplication. -/
lemma isomorphismsTop_comparison_right (f : Arrow C) :
    ((Δ).app f).right = ((μ).app f).left := by
  rfl

/-- The comparison is compatible with the points of the second-factor endofunctor. -/
lemma isomorphismsTop_comparison_point (f : Arrow C) :
    (lFun F).map ((point F).app f) ≫ (Δ).app f = (point F).app ((lFun F).obj f) := by
  ext <;> simp

/-- The comparison is compatible with the copoints of the first-factor endofunctor. -/
lemma isomorphismsTop_comparison_copoint (f : Arrow C) :
    (Δ).app f ≫ (rFun F).map ((copoint F).app f) =
      (copoint F).app ((rFun F).obj f) := by
  ext <;> simp

/-- The comparison distributes over multiplication for the identity-left factorization. -/
lemma isomorphismsTop_comparison_multiplication (f : Arrow C) :
    (lFun F).map ((μ).app f) ≫ (Δ).app f =
      (Δ).app ((rFun F).obj f) ≫ (rFun F).map ((Δ).app f) ≫
        (μ).app ((lFun F).obj f) := by
  ext <;> simp

/-- The comparison distributes over comultiplication for the identity-left factorization. -/
lemma isomorphismsTop_comparison_comultiplication (f : Arrow C) :
    (Δ).app f ≫ (rFun F).map ((δ).app f) =
      (δ).app ((rFun F).obj f) ≫ (lFun F).map
        (X := (rFun F ⋙ lFun F).obj f) (Y := (lFun F ⋙ rFun F).obj f)
        ((Δ).app f) ≫ (Δ).app ((lFun F).obj f) := by
  ext <;> simp

end RawLaws


/-- The identity-left functorial factorization, equipped with its explicit comultiplication,
multiplication, and distributive law. The raw law fields are the equations above, specialized to
this factorization. This definition unfolds to the accepted identity-left factorization and the
three explicit natural transformations. -/
@[expose]
def isomorphismsTopAlgebraicWFS : AlgebraicWFS (isomorphisms C) ⊤ where
  fact := isomorphismsTopFactorizationData
  δ := isomorphismsTopComultiplication
  μ := isomorphismsTopMultiplication
  left_counit := isomorphismsTop_left_counit
  right_counit := isomorphismsTop_right_counit
  coassoc := isomorphismsTop_coassoc
  left_unit := isomorphismsTop_left_unit
  right_unit := isomorphismsTop_right_unit
  assoc := isomorphismsTop_assoc
  Δ := isomorphismsTopComparison
  Δ_left := isomorphismsTop_comparison_left
  Δ_right := isomorphismsTop_comparison_right
  Δ_point := isomorphismsTop_comparison_point
  Δ_copoint := isomorphismsTop_comparison_copoint
  Δ_μ := isomorphismsTop_comparison_multiplication
  Δ_δ := isomorphismsTop_comparison_comultiplication

/-- The factorization stored in the identity-left algebraic system is the original one. -/
@[simp]
lemma isomorphismsTopAlgebraicWFS_fact :
    (isomorphismsTopAlgebraicWFS (C := C)).fact =
      isomorphismsTopFactorizationData := rfl

/-- Its middle-object functor is source projection on the arrow category. -/
@[simp]
lemma isomorphismsTopAlgebraicWFS_Z :
    (isomorphismsTopAlgebraicWFS (C := C)).fact.Z = Arrow.leftFunc := rfl

/-- Its first factor at every arrow is the identity on the source. -/
@[simp]
lemma isomorphismsTopAlgebraicWFS_i_app (f : Arrow C) :
    (isomorphismsTopAlgebraicWFS (C := C)).i.app f = 𝟙 f.left := rfl

/-- Its second factor at every arrow is the original arrow. -/
@[simp]
lemma isomorphismsTopAlgebraicWFS_p_app (f : Arrow C) :
    (isomorphismsTopAlgebraicWFS (C := C)).p.app f = f.hom := rfl

/-- The identity-left algebraic system is accessible whenever the base category is locally
presentable, by accessibility of the source-projection middle functor. -/
lemma isomorphismsTopAlgebraicWFS_isAccessible [IsLocallyPresentable.{w} C] :
    (isomorphismsTopAlgebraicWFS (C := C)).IsAccessible.{w} :=
  ⟨inferInstance, isomorphismsTopFactorizationData_Z_isAccessible⟩

namespace AlgebraicWFSChecks

open CategoryTheory

local notation "A₀" => isomorphismsTopAlgebraicWFS (C := Type 0)
local notation "f₀" => AccessibleWFSChecks.boolUnitArrow

/-- The middle object of the concrete factorization is `Bool`. -/
@[simp]
lemma boolUnit_Z_obj : (A₀).fact.Z.obj f₀ = Bool := rfl

/-- The concrete first factor is the identity on `Bool`. -/
@[simp]
lemma boolUnit_i_app : (A₀).i.app f₀ = 𝟙 Bool := rfl

/-- The concrete second factor is the original map from `Bool` to `PUnit`. -/
@[simp]
lemma boolUnit_p_app : (A₀).p.app f₀ = (f₀).hom := rfl

/-- On `Bool ⟶ PUnit`, the first-factor object is the identity arrow on `Bool`. -/
@[simp]
lemma boolUnit_lFun_obj : (A₀).lFun.obj f₀ = Arrow.mk (𝟙 Bool) := rfl

/-- The source of that first-factor object computes to `Bool`. -/
@[simp]
lemma boolUnit_lFun_obj_left : ((A₀).lFun.obj f₀).left = Bool := rfl

/-- The target of that first-factor object also computes to `Bool`. -/
@[simp]
lemma boolUnit_lFun_obj_right : ((A₀).lFun.obj f₀).right = Bool := rfl

/-- The second-factor object is the original nonidentity `Bool ⟶ PUnit` arrow. -/
@[simp]
lemma boolUnit_rFun_obj : (A₀).rFun.obj f₀ = Arrow.mk (f₀).hom := rfl

/-- The source of the second-factor object computes to `Bool`. -/
@[simp]
lemma boolUnit_rFun_obj_left : ((A₀).rFun.obj f₀).left = Bool := rfl

/-- The target of the second-factor object computes to `PUnit`. -/
@[simp]
lemma boolUnit_rFun_obj_right : ((A₀).rFun.obj f₀).right = PUnit := rfl

/-- The source object of the concrete comparison is the identity arrow on `Bool`. -/
@[simp]
lemma boolUnit_comparison_source :
    ((A₀).rFun ⋙ (A₀).lFun).obj f₀ = Arrow.mk (𝟙 Bool) := rfl

/-- The target object of the concrete comparison is also the identity arrow on `Bool`. -/
@[simp]
lemma boolUnit_comparison_target :
    ((A₀).lFun ⋙ (A₀).rFun).obj f₀ = Arrow.mk (𝟙 Bool) := rfl

/-- The concrete second factor sends `false` to the unique element of `PUnit`. -/
@[simp]
lemma boolUnit_rFun_obj_hom_false : ((A₀).rFun.obj f₀).hom false = PUnit.unit := rfl

/-- The concrete second factor sends `true` to the unique element of `PUnit`. -/
@[simp]
lemma boolUnit_rFun_obj_hom_true : ((A₀).rFun.obj f₀).hom true = PUnit.unit := rfl

/-- The copoint on the concrete arrow has identity source component. -/
@[simp]
lemma boolUnit_copoint_left : ((A₀).copoint.app f₀).left = 𝟙 Bool := rfl

/-- The copoint on the concrete arrow has the original map as target component. -/
@[simp]
lemma boolUnit_copoint_right : ((A₀).copoint.app f₀).right = (f₀).hom := rfl

/-- The point on the concrete arrow has identity source component. -/
@[simp]
lemma boolUnit_point_left : ((A₀).point.app f₀).left = 𝟙 Bool := rfl

/-- The point on the concrete arrow has identity target component. -/
@[simp]
lemma boolUnit_point_right : ((A₀).point.app f₀).right = 𝟙 PUnit := rfl

/-- The concrete comultiplication square has identity source component. -/
@[simp]
lemma boolUnit_comultiplication_left : ((A₀).δ.app f₀).left = 𝟙 Bool := rfl

/-- The concrete comultiplication square has identity middle component. -/
@[simp]
lemma boolUnit_comultiplication_right : ((A₀).δ.app f₀).right = 𝟙 Bool := rfl

/-- The concrete multiplication square has identity source component. -/
@[simp]
lemma boolUnit_multiplication_left : ((A₀).μ.app f₀).left = 𝟙 Bool := rfl

/-- The concrete multiplication square has identity target component. -/
@[simp]
lemma boolUnit_multiplication_right : ((A₀).μ.app f₀).right = 𝟙 PUnit := rfl

/-- The concrete comparison square has identity source component. -/
@[simp]
lemma boolUnit_comparison_left : ((A₀).Δ.app f₀).left = 𝟙 Bool := rfl

/-- The concrete comparison square has identity middle component. -/
@[simp]
lemma boolUnit_comparison_right : ((A₀).Δ.app f₀).right = 𝟙 Bool := rfl

/-- The concrete comparison square agrees with the comultiplication's middle component. -/
lemma boolUnit_comparison_left_eq_comultiplication_right :
    ((A₀).Δ.app f₀).left = ((A₀).δ.app f₀).right := (A₀).Δ_left f₀

/-- The concrete comparison square agrees with the multiplication's source component. -/
lemma boolUnit_comparison_right_eq_multiplication_left :
    ((A₀).Δ.app f₀).right = ((A₀).μ.app f₀).left := (A₀).Δ_right f₀

/-- The explicit algebraic system on `Type 0` is accessible at universe zero. -/
theorem isAccessible_type_zero : (A₀).IsAccessible.{0} :=
  isomorphismsTopAlgebraicWFS_isAccessible

end AlgebraicWFSChecks

end CategoryTheory.MorphismProperty
