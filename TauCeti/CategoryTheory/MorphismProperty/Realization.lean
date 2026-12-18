/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Weak factorization systems realized by a functorial factorization

The left and right classes realized by a functorial factorization are the retracts of its
first and second factors. We characterize when these classes form a weak factorization system
by coalgebra and algebra structures for the pointed endofunctors of the factorization.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The class of retracts of first factors of `F`. -/
def leftRetracts : MorphismProperty C := fun _ _ f =>
  ∃ g : Arrow C, Nonempty (RetractArrow f (F.i.app g))

/-- The class of retracts of second factors of `F`. -/
def rightRetracts : MorphismProperty C := fun _ _ f =>
  ∃ g : Arrow C, Nonempty (RetractArrow f (F.p.app g))

/-- Membership in `leftRetracts` is exhibited by a retract of a first factor. -/
lemma mem_leftRetracts_iff {X Y : C} (f : X ⟶ Y) :
    leftRetracts F f ↔ ∃ g : Arrow C, Nonempty (RetractArrow f (F.i.app g)) := Iff.rfl

/-- Membership in `rightRetracts` is exhibited by a retract of a second factor. -/
lemma mem_rightRetracts_iff {X Y : C} (f : X ⟶ Y) :
    rightRetracts F f ↔ ∃ g : Arrow C, Nonempty (RetractArrow f (F.p.app g)) := Iff.rfl

/-- A retract of a first factor belongs to the realized left class. -/
lemma leftRetracts_of_retract {X Y : C} {f : X ⟶ Y} (g : Arrow C)
    (h : RetractArrow f (F.i.app g)) : leftRetracts F f := ⟨g, ⟨h⟩⟩

/-- A retract of a second factor belongs to the realized right class. -/
lemma rightRetracts_of_retract {X Y : C} {f : X ⟶ Y} (g : Arrow C)
    (h : RetractArrow f (F.p.app g)) : rightRetracts F f := ⟨g, ⟨h⟩⟩

instance : (leftRetracts F).IsStableUnderRetracts where
  of_retract h hf := by
    obtain ⟨g, ⟨hg⟩⟩ := hf
    exact ⟨g, ⟨h.trans hg⟩⟩

instance : (rightRetracts F).IsStableUnderRetracts where
  of_retract h hf := by
    obtain ⟨g, ⟨hg⟩⟩ := hf
    exact ⟨g, ⟨h.trans hg⟩⟩

/-- Every first factor belongs to the realized left class, by the identity retract. -/
lemma leftRetracts_i (f : Arrow C) : leftRetracts F (F.i.app f) :=
  ⟨f, ⟨Retract.refl _⟩⟩

/-- Every second factor belongs to the realized right class, by the identity retract. -/
lemma rightRetracts_p (f : Arrow C) : rightRetracts F (F.p.app f) :=
  ⟨f, ⟨Retract.refl _⟩⟩

/-- The same functorial factorization, with its realized retract classes. -/
def realizedData : FunctorialFactorizationData (leftRetracts F) (rightRetracts F) where
  Z := F.Z
  i := F.i
  p := F.p
  fac := F.fac
  hi := leftRetracts_i F
  hp := rightRetracts_p F

/-- The realized classes have the factorization supplied by `F`. -/
theorem hasFactorization_realized : HasFactorization (leftRetracts F) (rightRetracts F) where
  nonempty_mapFactorizationData f := ⟨(realizedData F).factorizationData f⟩

namespace CopointedEndofunctor.Coalgebra

variable {F}
variable (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)

/-- The left component of a coalgebra structure for a first-factor endofunctor is the identity. -/
lemma str_left : A.str.left = 𝟙 A.obj.left := by
  have h := congrArg Arrow.Hom.left A.counit
  -- The left copoint component is the identity, so counit reduces to left identity equality.
  change A.str.left ≫ 𝟙 A.obj.left = 𝟙 A.obj.left at h
  exact (Category.comp_id A.str.left).symm.trans h

/-- The right component of a coalgebra structure is a section of the second factor. -/
lemma str_right_copoint : A.str.right ≫ F.p.app A.obj = 𝟙 A.obj.right := by
  have h := congrArg Arrow.Hom.right A.counit
  -- The right copoint component is the second factor, exposing the section equation.
  change A.str.right ≫ F.p.app A.obj = 𝟙 A.obj.right at h
  exact h

/-- The right component of a coalgebra structure splits the cloven-map square. -/
@[reassoc]
lemma hom_str_right : A.obj.hom ≫ A.str.right = F.i.app A.obj := by
  rw [← A.str.w]
  -- Rewriting by the structure square leaves the left identity supplied by counit.
  change A.str.left ≫ F.i.app A.obj = F.i.app A.obj
  rw [str_left]
  exact Category.id_comp _

end CopointedEndofunctor.Coalgebra

namespace PointedEndofunctor.Algebra

variable {F}
variable (B : PointedEndofunctor.Algebra F.rFun F.point)

/-- The right component of an algebra structure for a second-factor endofunctor is the identity. -/
lemma str_right : B.str.right = 𝟙 B.obj.right := by
  have h := congrArg Arrow.Hom.right B.unit
  -- The right point component is identity, so unit reduces to right identity equality.
  change 𝟙 B.obj.right ≫ B.str.right = 𝟙 B.obj.right at h
  exact (Category.id_comp B.str.right).symm.trans h

/-- The left component of an algebra structure is a retraction of the first factor. -/
lemma point_str_left : F.i.app B.obj ≫ B.str.left = 𝟙 B.obj.left := by
  have h := congrArg Arrow.Hom.left B.unit
  -- The left point component is the first factor, exposing the retraction equation.
  change F.i.app B.obj ≫ B.str.left = 𝟙 B.obj.left at h
  exact h

/-- The left component of an algebra structure splits the cloven-map square. -/
@[reassoc]
lemma str_left_hom : B.str.left ≫ B.obj.hom = F.p.app B.obj := by
  rw [B.str.w]
  -- Rewriting by the structure square and point right identity leaves the same second factor.
  change F.p.app B.obj ≫ B.str.right = F.p.app B.obj
  rw [str_right]
  exact Category.comp_id _

end PointedEndofunctor.Algebra

/-- The underlying morphism of the canonical lift between a coalgebra for the first-factor
endofunctor and an algebra for the second-factor endofunctor. -/
@[expose]
def structuredLiftMap (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    A.obj.right ⟶ B.obj.left :=
  A.str.right ≫ F.Z.map φ ≫ B.str.left

/-- The canonical lift map satisfies the left triangle, by naturality of the first factor. -/
lemma structuredLiftMap_fac_left (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    A.obj.hom ≫ structuredLiftMap F A B φ = φ.left := by
  -- Expose structuredLiftMap in order to compute its left triangle using first-factor naturality.
  change A.obj.hom ≫ A.str.right ≫ F.Z.map φ ≫ B.str.left = φ.left
  calc
    A.obj.hom ≫ A.str.right ≫ F.Z.map φ ≫ B.str.left =
        F.i.app A.obj ≫ F.Z.map φ ≫ B.str.left :=
      CopointedEndofunctor.Coalgebra.hom_str_right_assoc A _
    _ = φ.left ≫ F.i.app B.obj ≫ B.str.left := (F.i.naturality_assoc φ B.str.left).symm
    _ = φ.left ≫ 𝟙 B.obj.left :=
      congrArg (fun k ↦ φ.left ≫ k) (PointedEndofunctor.Algebra.point_str_left B)
    _ = φ.left := Category.comp_id _

/-- The canonical lift map satisfies the right triangle, by naturality of the second factor. -/
lemma structuredLiftMap_fac_right (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    structuredLiftMap F A B φ ≫ B.obj.hom = φ.right := by
  -- Expose structuredLiftMap in order to compute its right triangle using second-factor naturality.
  change (A.str.right ≫ F.Z.map φ ≫ B.str.left) ≫ B.obj.hom = φ.right
  calc
    (A.str.right ≫ F.Z.map φ ≫ B.str.left) ≫ B.obj.hom =
        A.str.right ≫ ((F.Z.map φ ≫ B.str.left) ≫ B.obj.hom) := Category.assoc _ _ _
    _ = A.str.right ≫ F.Z.map φ ≫ B.str.left ≫ B.obj.hom :=
      congrArg (fun k ↦ A.str.right ≫ k) (Category.assoc _ _ _)
    _ = A.str.right ≫ F.Z.map φ ≫ F.p.app B.obj :=
      congrArg (fun k ↦ A.str.right ≫ F.Z.map φ ≫ k)
        (PointedEndofunctor.Algebra.str_left_hom B)
    _ = A.str.right ≫ F.p.app A.obj ≫ φ.right :=
      congrArg (fun k ↦ A.str.right ≫ k) (F.p.naturality φ)
    _ = (A.str.right ≫ F.p.app A.obj) ≫ φ.right := (Category.assoc _ _ _).symm
    _ = 𝟙 A.obj.right ≫ φ.right :=
      congrArg (fun k ↦ k ≫ φ.right) (CopointedEndofunctor.Coalgebra.str_right_copoint A)
    _ = φ.right := Category.id_comp _

/-- The canonical lift between a coalgebra for the first-factor endofunctor and an algebra for
the second-factor endofunctor. -/
@[expose]
def structuredLift (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    Arrow.LiftStruct φ where
  l := structuredLiftMap F A B φ
  fac_left := structuredLiftMap_fac_left F A B φ
  fac_right := structuredLiftMap_fac_right F A B φ

/-- Computation of the underlying morphism of `structuredLift`. -/
@[simp]
lemma structuredLift_l (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    (structuredLift F A B φ).l = A.str.right ≫ F.Z.map φ ≫ B.str.left := rfl

/-- The left triangle for `structuredLift`. -/
lemma structuredLift_fac_left (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    A.obj.hom ≫ (structuredLift F A B φ).l = φ.left :=
  (structuredLift F A B φ).fac_left

/-- The right triangle for `structuredLift`. -/
lemma structuredLift_fac_right (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) (φ : A.obj ⟶ B.obj) :
    (structuredLift F A B φ).l ≫ B.obj.hom = φ.right :=
  (structuredLift F A B φ).fac_right

/-- A first-factor coalgebra has the left lifting property against a second-factor algebra. -/
theorem hasLiftingProperty_of_coalgebra_algebra
    (A : CopointedEndofunctor.Coalgebra F.lFun F.copoint)
    (B : PointedEndofunctor.Algebra F.rFun F.point) :
    HasLiftingProperty A.obj.hom B.obj.hom := by
  rw [Arrow.hasLiftingProperty_iff]
  intro φ
  exact ⟨structuredLift F A B φ⟩

/-- Every specific first factor has a coalgebra structure. -/
def HasFirstFactorCoalgebra : Prop :=
  ∀ f : Arrow C, ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint,
    A.obj = F.lFun.obj f

/-- Every specific second factor has an algebra structure. -/
def HasSecondFactorAlgebra : Prop :=
  ∀ f : Arrow C, ∃ A : PointedEndofunctor.Algebra F.rFun F.point,
    A.obj = F.rFun.obj f

/-- Introduction for first-factor coalgebra structures on the exact specified objects. -/
lemma hasFirstFactorCoalgebra_of (h : ∀ f : Arrow C,
    ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint, A.obj = F.lFun.obj f) :
    HasFirstFactorCoalgebra F := h

/-- Elimination for first-factor coalgebra structures on the exact specified objects. -/
lemma exists_coalgebra_obj (h : HasFirstFactorCoalgebra F) (f : Arrow C) :
    ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint, A.obj = F.lFun.obj f := h f

/-- Introduction for second-factor algebra structures on the exact specified objects. -/
lemma hasSecondFactorAlgebra_of (h : ∀ f : Arrow C,
    ∃ A : PointedEndofunctor.Algebra F.rFun F.point, A.obj = F.rFun.obj f) :
    HasSecondFactorAlgebra F := h

/-- Elimination for second-factor algebra structures on the exact specified objects. -/
lemma exists_algebra_obj (h : HasSecondFactorAlgebra F) (f : Arrow C) :
    ∃ A : PointedEndofunctor.Algebra F.rFun F.point, A.obj = F.rFun.obj f := h f

/-- A first factor lifts against a second factor when the specified structures exist. -/
theorem hasLiftingProperty_i_p (hL : HasFirstFactorCoalgebra F)
    (hR : HasSecondFactorAlgebra F) (f g : Arrow C) :
    HasLiftingProperty (F.i.app f) (F.p.app g) := by
  obtain ⟨A, hA⟩ := hL f
  obtain ⟨B, hB⟩ := hR g
  -- Compute source and target homs as the first and second factors for exact-object rewriting.
  change HasLiftingProperty (F.lFun.obj f).hom (F.rFun.obj g).hom
  rw [← hA, ← hB]
  exact hasLiftingProperty_of_coalgebra_algebra F A B

end CategoryTheory.MorphismProperty.FunctorialFactorizationData


namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- Lifting of first factors against second factors extends to both realized retract classes. -/
theorem hasLiftingProperty_of_leftRetracts_rightRetracts
    (hL : HasFirstFactorCoalgebra F) (hR : HasSecondFactorAlgebra F)
    {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : leftRetracts F i) (hp : rightRetracts F p) : HasLiftingProperty i p := by
  obtain ⟨f, ⟨hf⟩⟩ := hi
  obtain ⟨g, ⟨hg⟩⟩ := hp
  let _ := hasLiftingProperty_i_p F hL hR f g
  let _ := hg.rightLiftingProperty (F.i.app f)
  exact hf.leftLiftingProperty p

/-- The realized retract classes form a weak factorization system when every specified first
factor has a coalgebra structure and every specified second factor has an algebra structure. -/
theorem isWeakFactorizationSystem_realized (hL : HasFirstFactorCoalgebra F)
    (hR : HasSecondFactorAlgebra F) :
    IsWeakFactorizationSystem (leftRetracts F) (rightRetracts F) := by
  let _ := hasFactorization_realized F
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  exact hasLiftingProperty_of_leftRetracts_rightRetracts F hL hR i p hi hp

end CategoryTheory.MorphismProperty.FunctorialFactorizationData


namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The self-square whose diagonal gives a first-factor coalgebra structure. -/
theorem firstFactorSelfSquare (f : Arrow C) :
    CommSq (F.i.app (F.lFun.obj f)) (F.i.app f) (F.p.app (F.lFun.obj f))
      (𝟙 (F.Z.obj f)) :=
  ⟨(F.fac_app (f := F.lFun.obj f)).trans (Category.comp_id _).symm⟩

/-- The self-square whose diagonal gives a second-factor algebra structure. -/
theorem secondFactorSelfSquare (f : Arrow C) :
    CommSq (𝟙 (F.Z.obj f)) (F.i.app (F.rFun.obj f)) (F.p.app f)
      (F.p.app (F.rFun.obj f)) :=
  ⟨(Category.id_comp _).trans (F.fac_app (f := F.rFun.obj f)).symm⟩

/-- In a weak factorization system, a first factor lifts against the second factor of itself. -/
theorem hasLiftingProperty_firstFactor [IsWeakFactorizationSystem L R] (f : Arrow C) :
    HasLiftingProperty (F.i.app f) (F.p.app (F.lFun.obj f)) :=
  hasLiftingProperty_of_wfs _ _ (F.hi f) (F.hp (F.lFun.obj f))

/-- In a weak factorization system, the first factor of a second factor lifts against it. -/
theorem hasLiftingProperty_secondFactor [IsWeakFactorizationSystem L R] (f : Arrow C) :
    HasLiftingProperty (F.i.app (F.rFun.obj f)) (F.p.app f) :=
  hasLiftingProperty_of_wfs _ _ (F.hi (F.rFun.obj f)) (F.hp f)

/-- The chosen lift structure for the first-factor self-square. -/
@[expose]
noncomputable def firstFactorLiftStruct [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (firstFactorSelfSquare F f).LiftStruct :=
  ((hasLiftingProperty_firstFactor F f).sq_hasLift (firstFactorSelfSquare F f)).exists_lift.some

/-- The underlying section of the chosen first-factor lift structure. -/
@[expose]
noncomputable def firstFactorSection [IsWeakFactorizationSystem L R] (f : Arrow C) :
    F.Z.obj f ⟶ F.Z.obj (F.lFun.obj f) :=
  (firstFactorLiftStruct F f).l

/-- The left triangle of the first-factor self-square. -/
@[simp]
lemma i_firstFactorSection [IsWeakFactorizationSystem L R] (f : Arrow C) :
    F.i.app f ≫ firstFactorSection F f = F.i.app (F.lFun.obj f) :=
  (firstFactorLiftStruct F f).fac_left

/-- The right triangle of the first-factor self-square. -/
@[simp]
lemma firstFactorSection_p [IsWeakFactorizationSystem L R] (f : Arrow C) :
    firstFactorSection F f ≫ F.p.app (F.lFun.obj f) = 𝟙 (F.Z.obj f) :=
  (firstFactorLiftStruct F f).fac_right

/-- The chosen lift structure for the second-factor self-square. -/
@[expose]
noncomputable def secondFactorLiftStruct [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (secondFactorSelfSquare F f).LiftStruct :=
  ((hasLiftingProperty_secondFactor F f).sq_hasLift (secondFactorSelfSquare F f)).exists_lift.some

/-- The underlying retraction of the chosen second-factor lift structure. -/
@[expose]
noncomputable def secondFactorRetraction [IsWeakFactorizationSystem L R] (f : Arrow C) :
    F.Z.obj (F.rFun.obj f) ⟶ F.Z.obj f :=
  (secondFactorLiftStruct F f).l

/-- The left triangle of the second-factor self-square. -/
@[simp]
lemma i_secondFactorRetraction [IsWeakFactorizationSystem L R] (f : Arrow C) :
    F.i.app (F.rFun.obj f) ≫ secondFactorRetraction F f = 𝟙 (F.Z.obj f) :=
  (secondFactorLiftStruct F f).fac_left

/-- The right triangle of the second-factor self-square. -/
@[simp]
lemma secondFactorRetraction_p [IsWeakFactorizationSystem L R] (f : Arrow C) :
    secondFactorRetraction F f ≫ F.p.app f = F.p.app (F.rFun.obj f) :=
  (secondFactorLiftStruct F f).fac_right

/-- The WFS-induced coalgebra structure on the exact first-factor object. -/
@[expose]
noncomputable def firstFactorCoalgebra [IsWeakFactorizationSystem L R] (f : Arrow C) :
    CopointedEndofunctor.Coalgebra F.lFun F.copoint where
  obj := F.lFun.obj f
  str := Arrow.homMk (𝟙 f.left) (firstFactorSection F f)
    ((Category.id_comp _).trans (i_firstFactorSection F f).symm)
  counit := by
    apply Arrow.hom_ext
    -- The left copoint component is identity, reducing this counit component to id ≫ id = id.
    · change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
      exact Category.comp_id _
    -- The right copoint component is the second factor, leaving the section right triangle.
    · change firstFactorSection F f ≫ F.p.app (F.lFun.obj f) = 𝟙 (F.Z.obj f)
      exact firstFactorSection_p F f

/-- The underlying arrow of the WFS-induced first-factor coalgebra is definitionally correct. -/
@[simp]
lemma firstFactorCoalgebra_obj [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (firstFactorCoalgebra F f).obj = F.lFun.obj f := rfl

/-- Computation of the left component of the WFS-induced coalgebra structure. -/
@[simp]
lemma firstFactorCoalgebra_str_left [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (firstFactorCoalgebra F f).str.left = 𝟙 f.left := rfl

/-- Computation of the right component of the WFS-induced coalgebra structure. -/
@[simp]
lemma firstFactorCoalgebra_str_right [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (firstFactorCoalgebra F f).str.right = firstFactorSection F f := rfl

/-- Every specified first factor has its WFS-induced coalgebra structure. -/
theorem hasFirstFactorCoalgebra_of_wfs [IsWeakFactorizationSystem L R] :
    HasFirstFactorCoalgebra F := fun f => ⟨firstFactorCoalgebra F f, rfl⟩

/-- The WFS-induced algebra structure on the exact second-factor object. -/
@[expose]
noncomputable def secondFactorAlgebra [IsWeakFactorizationSystem L R] (f : Arrow C) :
    PointedEndofunctor.Algebra F.rFun F.point where
  obj := F.rFun.obj f
  str := Arrow.homMk (secondFactorRetraction F f) (𝟙 f.right)
    ((secondFactorRetraction_p F f).trans (Category.comp_id _).symm)
  unit := by
    apply Arrow.hom_ext
    -- The left point component is the first factor, leaving the retraction left triangle.
    · change F.i.app (F.rFun.obj f) ≫ secondFactorRetraction F f = 𝟙 (F.Z.obj f)
      exact i_secondFactorRetraction F f
    -- The right point component is identity, reducing this unit component to id ≫ id = id.
    · change 𝟙 f.right ≫ 𝟙 f.right = 𝟙 f.right
      exact Category.comp_id _

/-- The underlying arrow of the WFS-induced second-factor algebra is definitionally correct. -/
@[simp]
lemma secondFactorAlgebra_obj [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (secondFactorAlgebra F f).obj = F.rFun.obj f := rfl

/-- Computation of the left component of the WFS-induced algebra structure. -/
@[simp]
lemma secondFactorAlgebra_str_left [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (secondFactorAlgebra F f).str.left = secondFactorRetraction F f := rfl

/-- Computation of the right component of the WFS-induced algebra structure. -/
@[simp]
lemma secondFactorAlgebra_str_right [IsWeakFactorizationSystem L R] (f : Arrow C) :
    (secondFactorAlgebra F f).str.right = 𝟙 f.right := rfl

/-- Every specified second factor has its WFS-induced algebra structure. -/
theorem hasSecondFactorAlgebra_of_wfs [IsWeakFactorizationSystem L R] :
    HasSecondFactorAlgebra F := fun f => ⟨secondFactorAlgebra F f, rfl⟩

end CategoryTheory.MorphismProperty.FunctorialFactorizationData


namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R)

/-- The class identified by a WFS-compatible functorial factorization is exactly the class of
retracts of its first factors. -/
theorem leftRetracts_eq_of_wfs [IsWeakFactorizationSystem L R] : leftRetracts F = L := by
  apply le_antisymm
  · intro X Y f hf
    obtain ⟨g, ⟨hg⟩⟩ := hf
    rw [← llp_eq_of_wfs L R]
    apply of_retract hg
    rw [llp_eq_of_wfs L R]
    exact F.hi g
  · intro X Y f hf
    let f' := Arrow.mk f
    let _ := hasLiftingProperty_of_wfs f (F.p.app f') hf (F.hp f')
    exact ⟨f', ⟨RetractArrow.ofLeftLiftingProperty (F.fac_app (f := f'))⟩⟩

/-- The class identified by a WFS-compatible functorial factorization is exactly the class of
retracts of its second factors. -/
theorem rightRetracts_eq_of_wfs [IsWeakFactorizationSystem L R] : rightRetracts F = R := by
  apply le_antisymm
  · intro X Y f hf
    obtain ⟨g, ⟨hg⟩⟩ := hf
    rw [← rlp_eq_of_wfs L R]
    apply of_retract hg
    rw [rlp_eq_of_wfs L R]
    exact F.hp g
  · intro X Y f hf
    let f' := Arrow.mk f
    let _ := hasLiftingProperty_of_wfs (F.i.app f') f (F.hi f') hf
    exact ⟨f', ⟨RetractArrow.ofRightLiftingProperty (F.fac_app (f := f'))⟩⟩

/-- A complete realization characterization for arbitrary enclosing classes. The two class
identities are necessary: `FunctorialFactorizationData` only assumes `F.hi` and `F.hp`. -/
theorem isWeakFactorizationSystem_iff_realization :
    IsWeakFactorizationSystem L R ↔
      leftRetracts F = L ∧ rightRetracts F = R ∧
        HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F := by
  constructor
  · intro h
    let _ := h
    exact ⟨leftRetracts_eq_of_wfs F, rightRetracts_eq_of_wfs F,
      hasFirstFactorCoalgebra_of_wfs F, hasSecondFactorAlgebra_of_wfs F⟩
  · rintro ⟨hL, hR, hcoal, halg⟩
    have h := isWeakFactorizationSystem_realized F hcoal halg
    rw [hL, hR] at h
    exact h

/-- GKR Lemma 3.1 for the unique realized classes: they form a WFS precisely when the specified
first and second factors carry the respective coalgebra and algebra structures. -/
theorem isWeakFactorizationSystem_realized_iff :
    IsWeakFactorizationSystem (leftRetracts F) (rightRetracts F) ↔
      HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F := by
  constructor
  · intro h
    let _ := h
    exact ⟨hasFirstFactorCoalgebra_of_wfs (realizedData F),
      hasSecondFactorAlgebra_of_wfs (realizedData F)⟩
  · rintro ⟨hL, hR⟩
    exact isWeakFactorizationSystem_realized F hL hR

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
