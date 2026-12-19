/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Algebraic
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicClovenRight

/-!
# The double category of algebras of an algebraic weak factorization system

A vertical arrow is an ordinary arrow together with a full algebra for the second-factor monad.
A cell is a commutative square whose induced arrow morphism is an algebra morphism. The indexed
presentations keep the source and target of the ordinary arrow definitionally correct.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (A : AlgebraicWFS L R)

/-- The canonical free algebra on an arrow, regarded as data on its second factor. -/
@[expose]
def secondFactorAlgebra (f : Arrow C) : A.toMonad.Algebra :=
  A.toMonad.free.obj f

@[simp]
lemma secondFactorAlgebra_A (f : Arrow C) :
    (secondFactorAlgebra A f).A = A.fact.rFun.obj f := rfl

@[simp]
lemma secondFactorAlgebra_A_hom (f : Arrow C) :
    (secondFactorAlgebra A f).A.hom = A.fact.p.app f := rfl

/-- A full algebra for the second-factor monad on the exact arrow `f`. -/
structure AlgebraOn (A : AlgebraicWFS L R) (f : Arrow C) where
  /-- The algebra structure square. -/
  str : A.fact.rFun.obj f ⟶ f
  /-- The unit equation for the second-factor monad. -/
  unit : A.fact.point.app f ≫ str = 𝟙 f
  /-- The associativity equation for the second-factor monad. -/
  assoc : A.μ.app f ≫ str = A.fact.rFun.map str ≫ str

namespace AlgebraOn

variable {A} {f : Arrow C}

/-- The corresponding bundled Eilenberg--Moore algebra. -/
@[expose] def toMonadAlgebra (a : AlgebraOn A f) : A.toMonad.Algebra where
  A := f
  a := a.str
  unit := a.unit
  assoc := a.assoc

/-- Forget the monad associativity equation, retaining the pointed algebra. -/
@[expose] def toClovR (a : AlgebraOn A f) : ClovR A.fact where
  obj := f
  str := a.str
  unit := a.unit

@[simp] lemma toMonadAlgebra_A (a : AlgebraOn A f) : a.toMonadAlgebra.A = f := rfl
@[simp] lemma toMonadAlgebra_a (a : AlgebraOn A f) : a.toMonadAlgebra.a = a.str := rfl
@[simp] lemma toClovR_obj (a : AlgebraOn A f) : a.toClovR.obj = f := rfl
@[simp] lemma toClovR_str (a : AlgebraOn A f) : a.toClovR.str = a.str := rfl

/-- Equality of full algebra structures is determined by their structure squares. -/
@[ext] theorem ext {a b : AlgebraOn A f} (h : a.str = b.str) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The diagonal retraction selected by an algebra structure. -/
abbrev retractionMap (a : AlgebraOn A f) : A.fact.Z.obj f ⟶ f.left := a.str.left

/-- The right component of an algebra structure square is the identity. -/
lemma str_right (a : AlgebraOn A f) : a.str.right = 𝟙 f.right :=
  PointedEndofunctor.Algebra.str_right a.toClovR

/-- The retraction is a retraction of the first factor. -/
lemma i_retractionMap (a : AlgebraOn A f) : A.fact.i.app f ≫ a.retractionMap = 𝟙 f.left :=
  ClovR.i_retractionMap a.toClovR

/-- The retraction computes the second factor. -/
lemma retractionMap_hom (a : AlgebraOn A f) : a.retractionMap ≫ f.hom = A.fact.p.app f :=
  ClovR.retractionMap_hom a.toClovR

end AlgebraOn

/-- An indexed vertical arrow: a full algebra on its exact underlying ordinary arrow. -/
structure VerticalAlgebra (A : AlgebraicWFS L R) (X Y : C) where
  /-- The underlying ordinary arrow. -/
  hom : X ⟶ Y
  /-- Full second-factor-monad algebra data on `Arrow.mk hom`. -/
  algebra : AlgebraOn A (Arrow.mk hom)

namespace VerticalAlgebra

variable {A} {X Y : C}

/-- The underlying object of the arrow category. -/
@[expose] def toArrow (f : VerticalAlgebra A X Y) : Arrow C := Arrow.mk f.hom

@[simp] lemma toArrow_left (f : VerticalAlgebra A X Y) : f.toArrow.left = X := rfl
@[simp] lemma toArrow_right (f : VerticalAlgebra A X Y) : f.toArrow.right = Y := rfl
@[simp] lemma toArrow_hom (f : VerticalAlgebra A X Y) : f.toArrow.hom = f.hom := rfl

/-- The algebra structure square on the underlying arrow. -/
abbrev str (f : VerticalAlgebra A X Y) : A.fact.rFun.obj f.toArrow ⟶ f.toArrow :=
  f.algebra.str

/-- The diagonal retraction of a vertical algebra. -/
abbrev retractionMap (f : VerticalAlgebra A X Y) : A.fact.Z.obj f.toArrow ⟶ X :=
  f.algebra.retractionMap

@[simp] lemma str_right (f : VerticalAlgebra A X Y) : f.str.right = 𝟙 Y := f.algebra.str_right

@[simp] lemma i_retractionMap (f : VerticalAlgebra A X Y) :
    A.fact.i.app f.toArrow ≫ f.retractionMap = 𝟙 X := f.algebra.i_retractionMap

@[simp] lemma retractionMap_hom (f : VerticalAlgebra A X Y) :
    f.retractionMap ≫ f.hom = A.fact.p.app f.toArrow := f.algebra.retractionMap_hom

end VerticalAlgebra

/-- The left component of comultiplication is the identity. -/
@[simp] lemma comultiplication_left (A : AlgebraicWFS L R) (f : Arrow C) :
    (A.δ.app f).left = 𝟙 f.left := by
  have h := congrArg Arrow.Hom.left (A.left_counit f)
  change (A.δ.app f).left ≫ 𝟙 f.left = 𝟙 f.left at h
  exact (Category.comp_id _).symm.trans h

/-- The right component of multiplication is the identity. -/
@[simp] lemma multiplication_right (A : AlgebraicWFS L R) (f : Arrow C) :
    (A.μ.app f).right = 𝟙 f.right := by
  have h := congrArg Arrow.Hom.right (A.left_unit f)
  change 𝟙 f.right ≫ (A.μ.app f).right = 𝟙 f.right at h
  exact (Category.id_comp _).symm.trans h

/-- The free full algebra on `f`, supported by its exact second-factor arrow. -/
@[expose] def freeAlgebraOn (f : Arrow C) : AlgebraOn A (A.fact.rFun.obj f) where
  str := (secondFactorAlgebra A f).a
  unit := (secondFactorAlgebra A f).unit
  assoc := (secondFactorAlgebra A f).assoc

@[simp] lemma freeAlgebraOn_retractionMap (f : Arrow C) :
    (freeAlgebraOn A f).retractionMap = (A.μ.app f).left := rfl

/-- The free algebra on `f`, as an indexed vertical arrow on the actual second factor `R f`. -/
@[expose] def freeVerticalAlgebra (f : Arrow C) :
    VerticalAlgebra A (A.fact.Z.obj f) f.right where
  hom := A.fact.p.app f
  algebra := freeAlgebraOn A f

@[simp] lemma freeVerticalAlgebra_hom (f : Arrow C) :
    (freeVerticalAlgebra A f).hom = A.fact.p.app f := rfl

@[simp] lemma freeVerticalAlgebra_str (f : Arrow C) :
    (freeVerticalAlgebra A f).str = A.μ.app f := rfl

/-- A full coalgebra for the first-factor comonad on the exact arrow `f`. -/
structure CoalgebraOn (A : AlgebraicWFS L R) (f : Arrow C) where
  /-- The coalgebra structure square. -/
  str : f ⟶ A.fact.lFun.obj f
  /-- The counit equation for the first-factor comonad. -/
  counit : str ≫ A.fact.copoint.app f = 𝟙 f
  /-- The coassociativity equation for the first-factor comonad. -/
  coassoc : str ≫ A.δ.app f = str ≫ A.fact.lFun.map str

namespace CoalgebraOn

variable {A} {f : Arrow C}

/-- The diagonal section selected by a coalgebra structure. -/
abbrev sectionMap (k : CoalgebraOn A f) : f.right ⟶ A.fact.Z.obj f := k.str.right

/-- The corresponding bundled Eilenberg--Moore coalgebra. -/
@[expose] def toComonadCoalgebra (k : CoalgebraOn A f) : A.toComonad.Coalgebra where
  A := f
  a := k.str
  counit := k.counit
  coassoc := k.coassoc

@[simp] lemma toComonadCoalgebra_A (k : CoalgebraOn A f) :
    k.toComonadCoalgebra.A = f := rfl

@[simp] lemma toComonadCoalgebra_a (k : CoalgebraOn A f) :
    k.toComonadCoalgebra.a = k.str := rfl

end CoalgebraOn

/-- A square compatible with two exact-arrow full coalgebra structures. -/
structure CoalgebraHomOn {f f' : Arrow C} (k : CoalgebraOn A f)
    (k' : CoalgebraOn A f') where
  /-- The underlying square in the arrow category. -/
  square : f ⟶ f'
  /-- Compatibility with the coalgebra structure squares. -/
  comm : k.str ≫ A.fact.lFun.map square = square ≫ k'.str

/-- A square compatible with two exact-arrow full algebra structures. -/
structure AlgebraHomOn {f f' : Arrow C} (a : AlgebraOn A f) (a' : AlgebraOn A f') where
  /-- The underlying square in the arrow category. -/
  square : f ⟶ f'
  /-- Compatibility with the algebra structure squares. -/
  comm : A.fact.rFun.map square ≫ a'.str = a.str ≫ square

/-- The canonical cofree coalgebra with its exact first-factor arrow. -/
@[expose] def cofreeCoalgebraOn (f : Arrow C) : CoalgebraOn A (A.fact.lFun.obj f) where
  str := A.δ.app f
  counit := A.left_counit f
  coassoc := (A.coassoc f).symm

@[simp] lemma cofreeCoalgebraOn_sectionMap (f : Arrow C) :
    (cofreeCoalgebraOn A f).sectionMap = (A.δ.app f).right := rfl

/-- A lifting operation for `g`, natural in exact-arrow full coalgebras. -/
structure CoalgebraLiftOperation (A : AlgebraicWFS L R) (g : Arrow C) where
  /-- The selected diagonal filler. -/
  lift {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g) : f.right ⟶ g.left
  /-- The upper triangle of the selected filler. -/
  fac_left {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g) :
    f.hom ≫ lift k square = square.left
  /-- The lower triangle of the selected filler. -/
  fac_right {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g) :
    lift k square ≫ g.hom = square.right
  /-- Naturality in a compatible coalgebra square. -/
  naturality {f f' : Arrow C} {k : CoalgebraOn A f} {k' : CoalgebraOn A f'}
    (θ : CoalgebraHomOn A k' k) (square : f ⟶ g) :
    lift k' (θ.square ≫ square) = θ.square.right ≫ lift k square

namespace CoalgebraLiftOperation

variable {A} {g : Arrow C}

/-- The canonical lifting operation associated with a full algebra. -/
@[expose] def ofAlgebra (a : AlgebraOn A g) : CoalgebraLiftOperation A g where
  lift k square := k.sectionMap ≫ A.fact.Z.map square ≫ a.retractionMap
  fac_left k square := structuredLiftMap_fac_left A.fact
    { obj := _, str := k.str, counit := k.counit } a.toClovR square
  fac_right k square := structuredLiftMap_fac_right A.fact
    { obj := _, str := k.str, counit := k.counit } a.toClovR square
  naturality := by
    intro f f' k k' θ square
    have h := congrArg Arrow.Hom.right θ.comm
    change k'.sectionMap ≫ A.fact.Z.map θ.square = θ.square.right ≫ k.sectionMap at h
    rw [A.fact.Z.map_comp, ← Category.assoc, ← Category.assoc, h]
    simp only [Category.assoc]

/-- The formula for a canonical algebra lift. -/
@[simp] lemma ofAlgebra_lift (a : AlgebraOn A g) {f : Arrow C} (k : CoalgebraOn A f)
    (square : f ⟶ g) :
    (ofAlgebra a).lift k square = k.sectionMap ≫ A.fact.Z.map square ≫ a.retractionMap := rfl

end CoalgebraLiftOperation

/-- The canonical self square from the first factor of `g` to `g`. -/
abbrev selfSquare (g : Arrow C) : A.fact.lFun.obj g ⟶ g := A.fact.copoint.app g

/-- The lift of the cofree coalgebra on `g` against an algebra on `g`, evaluated on its
counit square. -/
@[expose] def selfLift (a : AlgebraOn A g) : A.fact.Z.obj g ⟶ g.left :=
  (CoalgebraLiftOperation.ofAlgebra a).lift (cofreeCoalgebraOn A g) (selfSquare A g)

/-- The self lift is exactly the algebra retraction. -/
@[simp] lemma selfLift_eq_retractionMap (a : AlgebraOn A g) : selfLift A a = a.retractionMap := by
  unfold selfLift CoalgebraLiftOperation.ofAlgebra
  let s : A.fact.Z.obj g ⟶ A.fact.Z.obj (A.fact.lFun.obj g) := (A.δ.app g).right
  have h := congrArg Arrow.Hom.right (A.right_counit g)
  -- Expose the comultiplication component with its exact source and target, rather than a
  -- right endpoint hidden inside an `Arrow.Hom` type.
  change s ≫ A.fact.Z.map (A.fact.copoint.app g) = 𝟙 (A.fact.Z.obj g) at h
  change s ≫ A.fact.Z.map (A.fact.copoint.app g) ≫ a.retractionMap = a.retractionMap
  rw [← Category.assoc, h, Category.id_comp]

/-- Two full algebra structures on the same arrow agree when their lifting operations agree. -/
theorem AlgebraOn.ext_of_lift_eq {a b : AlgebraOn A g}
    (h : ∀ {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g),
      (CoalgebraLiftOperation.ofAlgebra a).lift k square =
        (CoalgebraLiftOperation.ofAlgebra b).lift k square) : a = b := by
  apply AlgebraOn.ext
  apply Arrow.hom_ext
  · change a.retractionMap = b.retractionMap
    rw [← selfLift_eq_retractionMap A a, ← selfLift_eq_retractionMap A b]
    exact h _ _
  · rw [a.str_right, b.str_right]

namespace CoalgebraOn

variable {A} {f g : Arrow C}

/-- The universal square from a full coalgebra to the cofree coalgebra on the target of an
ordinary arrow square. -/
@[expose] def cofreeHom (k : CoalgebraOn A f) (square : f ⟶ g) :
    CoalgebraHomOn A k (cofreeCoalgebraOn A g) where
  square := k.str ≫ A.fact.lFun.map square
  comm := by
    -- Expose the cofree comultiplication component before using coalgebra coassociativity.
    calc
      k.str ≫ A.fact.lFun.map (k.str ≫ A.fact.lFun.map square) =
          (k.str ≫ A.fact.lFun.map k.str) ≫ (A.fact.lFun ⋙ A.fact.lFun).map square := by
        simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
      _ = (k.str ≫ A.δ.app f) ≫ (A.fact.lFun ⋙ A.fact.lFun).map square :=
        congrArg (fun t ↦ t ≫ (A.fact.lFun ⋙ A.fact.lFun).map square) k.coassoc.symm
      _ = k.str ≫ (A.δ.app f ≫ (A.fact.lFun ⋙ A.fact.lFun).map square) :=
        Category.assoc _ _ _
      _ = k.str ≫ (A.fact.lFun.map square ≫ A.δ.app g) :=
        congrArg (fun t ↦ k.str ≫ t) (A.δ.naturality square).symm
      _ = (k.str ≫ A.fact.lFun.map square) ≫ A.δ.app g :=
        (Category.assoc _ _ _).symm

@[simp] lemma cofreeHom_square_self (k : CoalgebraOn A f) (square : f ⟶ g) :
    (cofreeHom k square).square ≫ selfSquare A g = square := by
  unfold cofreeHom selfSquare
  change (k.str ≫ A.fact.lFun.map square) ≫ A.fact.copoint.app g = square
  rw [Category.assoc, A.fact.copoint.naturality square, ← Category.assoc, k.counit,
    Category.id_comp, Functor.id_map]

end CoalgebraOn

namespace CoalgebraLiftOperation

variable {A} {g : Arrow C}

/-- The second square appearing in Bourke--Garner's coherence condition (2.9). -/
@[expose] def multiplicationSquare (op : CoalgebraLiftOperation A g) (f : Arrow C)
    (square : A.fact.lFun.obj f ⟶ g) : A.fact.lFun.obj (A.fact.rFun.obj f) ⟶ g := by
  let m : (A.fact.lFun.obj (A.fact.rFun.obj f)).right ⟶ (A.fact.lFun.obj f).right :=
    (A.μ.app f).left
  refine Arrow.homMk (op.lift (cofreeCoalgebraOn A f) square) (m ≫ square.right) ?_
  let n : (A.fact.lFun.obj f).right ⟶ (A.fact.lFun.obj f).right :=
    A.fact.i.app (A.fact.rFun.obj f) ≫ m
  have hu : n = 𝟙 (A.fact.lFun.obj f).right := congrArg Arrow.Hom.left (A.left_unit f)
  refine (op.fac_right (cofreeCoalgebraOn A f) square).trans ?_
  rw [← Category.assoc]
  change square.right = n ≫ square.right
  rw [hu, Category.id_comp]

@[simp] lemma multiplicationSquare_left (op : CoalgebraLiftOperation A g) (f : Arrow C)
    (square : A.fact.lFun.obj f ⟶ g) :
    (op.multiplicationSquare f square).left = op.lift (cofreeCoalgebraOn A f) square := by
  unfold multiplicationSquare
  rfl

@[simp] lemma multiplicationSquare_right (op : CoalgebraLiftOperation A g) (f : Arrow C)
    (square : A.fact.lFun.obj f ⟶ g) :
    (op.multiplicationSquare f square).right = (A.μ.app f).left ≫ square.right := by
  unfold multiplicationSquare
  rfl

/-- Coherence of a lifting operation with the multiplication of the second-factor monad. -/
@[expose] def IsCoherent (op : CoalgebraLiftOperation A g) : Prop :=
  ∀ (f : Arrow C) (square : A.fact.lFun.obj f ⟶ g),
    (A.μ.app f).left ≫ op.lift (cofreeCoalgebraOn A f) square =
      op.lift (cofreeCoalgebraOn A (A.fact.rFun.obj f)) (op.multiplicationSquare f square)

/-- The retraction selected by evaluating a lifting operation on the canonical self square. -/
@[expose] def retraction (op : CoalgebraLiftOperation A g) : A.fact.Z.obj g ⟶ g.left :=
  op.lift (cofreeCoalgebraOn A g) (selfSquare A g)

/-- Construct a full monad algebra from a coherent natural lifting operation. -/
@[expose] def toAlgebra (op : CoalgebraLiftOperation A g) (hop : op.IsCoherent) :
    AlgebraOn A g where
  str := Arrow.homMk (op.retraction) (𝟙 g.right)
    ((op.fac_right _ _).trans (Category.comp_id _).symm)
  unit := by
    apply Arrow.hom_ext
    · change A.fact.i.app g ≫ op.retraction = 𝟙 g.left
      exact op.fac_left (cofreeCoalgebraOn A g) (selfSquare A g)
    · change 𝟙 g.right ≫ 𝟙 g.right = 𝟙 g.right
      exact Category.id_comp _
  assoc := by
    let str : A.fact.rFun.obj g ⟶ g := Arrow.homMk (op.retraction) (𝟙 g.right)
      ((op.fac_right _ _).trans (Category.comp_id _).symm)
    let m : A.fact.Z.obj (A.fact.rFun.obj g) ⟶ A.fact.Z.obj g := (A.μ.app g).left
    let z : A.fact.Z.obj (A.fact.rFun.obj g) ⟶ A.fact.Z.obj g := A.fact.Z.map str
    let θ : CoalgebraHomOn A (cofreeCoalgebraOn A (A.fact.rFun.obj g))
        (cofreeCoalgebraOn A g) :=
      { square := A.fact.lFun.map str
        comm := by
          -- Component form of naturality of comultiplication for the algebra structure square.
          change A.δ.app (A.fact.rFun.obj g) ≫ (A.fact.lFun ⋙ A.fact.lFun).map str =
            A.fact.lFun.map str ≫ A.δ.app g
          exact (A.δ.naturality str).symm }
    have hs : op.multiplicationSquare g (selfSquare A g) = θ.square ≫ selfSquare A g := by
      apply Arrow.hom_ext
      · rw [multiplicationSquare_left]
        change op.retraction = op.retraction ≫ 𝟙 g.left
        exact (Category.comp_id _).symm
      · rw [multiplicationSquare_right]
        change m ≫ A.fact.p.app g = z ≫ A.fact.p.app g
        have hμ : m ≫ A.fact.p.app g = A.fact.p.app (A.fact.rFun.obj g) := by
          have h := (A.μ.app g).w
          simp only [rFun_obj_hom, Functor.comp_obj] at h
          rw [multiplication_right] at h
          exact h.trans (Category.comp_id _)
        have hp : z ≫ A.fact.p.app g = A.fact.p.app (A.fact.rFun.obj g) := by
          have h := A.fact.p.naturality str
          change z ≫ A.fact.p.app g = A.fact.p.app (A.fact.rFun.obj g) ≫ str.right at h
          rw [show str.right = 𝟙 g.right from rfl] at h
          exact h.trans (Category.comp_id _)
        exact hμ.trans hp.symm
    change A.μ.app g ≫ str = A.fact.rFun.map str ≫ str
    apply Arrow.hom_ext
    · change m ≫ op.retraction = z ≫ op.retraction
      rw [show m ≫ op.retraction =
          op.lift (cofreeCoalgebraOn A (A.fact.rFun.obj g))
            (op.multiplicationSquare g (selfSquare A g)) from hop g (selfSquare A g),
        hs, op.naturality θ (selfSquare A g)]
      rfl
    · change (A.μ.app g).right ≫ str.right = (A.fact.rFun.map str).right ≫ str.right
      have hr : str.right = 𝟙 g.right := rfl
      rw [multiplication_right, rFun_map_right, hr]

/-- The algebra constructor recomputes the original coherent lifting operation. -/
@[simp] theorem toAlgebra_lift (op : CoalgebraLiftOperation A g) (hop : op.IsCoherent)
    {f : Arrow C} (k : CoalgebraOn A f) (square : f ⟶ g) :
    (ofAlgebra (op.toAlgebra hop)).lift k square = op.lift k square := by
  let θ := k.cofreeHom square
  calc
    (ofAlgebra (op.toAlgebra hop)).lift k square = θ.square.right ≫ op.retraction := by
      change k.sectionMap ≫ A.fact.Z.map square ≫ op.retraction = θ.square.right ≫ op.retraction
      rw [show θ.square.right = k.sectionMap ≫ A.fact.Z.map square from rfl]
      exact (Category.assoc k.sectionMap (A.fact.Z.map square) op.retraction).symm
    _ = op.lift k (θ.square ≫ selfSquare A g) := (op.naturality θ (selfSquare A g)).symm
    _ = op.lift k square := by rw [k.cofreeHom_square_self square]

end CoalgebraLiftOperation

/-- The universal full-algebra morphism out of the free algebra on `f`. -/
@[expose] def freeAlgebraHom {f g : Arrow C} (a : AlgebraOn A g) (square : f ⟶ g) :
    AlgebraHomOn A (freeAlgebraOn A f) a where
  square := A.fact.rFun.map square ≫ a.str
  comm := by
    -- Use multiplication as the structure square of the free algebra on `f`.
    change A.fact.rFun.map (A.fact.rFun.map square ≫ a.str) ≫ a.str =
      A.μ.app f ≫ (A.fact.rFun.map square ≫ a.str)
    simp only [Functor.map_comp, Category.assoc, ← a.assoc]
    exact A.μ.naturality_assoc square a.str

/-- The underlying square of the universal free-algebra morphism. -/
@[simp] lemma freeAlgebraHom_square {f g : Arrow C} (a : AlgebraOn A g) (square : f ⟶ g) :
    (freeAlgebraHom A a square).square = A.fact.rFun.map square ≫ a.str := rfl

/-- Precomposing the universal free-algebra morphism with the point recovers the input square. -/
@[simp] lemma freeAlgebraHom_point {f g : Arrow C} (a : AlgebraOn A g) (square : f ⟶ g) :
    A.fact.point.app f ≫ (freeAlgebraHom A a square).square = square := by
  change A.fact.point.app f ≫ (A.fact.rFun.map square ≫ a.str) = square
  rw [← Category.assoc, ← A.fact.point.naturality square, Category.assoc, a.unit]
  simp only [Functor.id_map]
  exact Category.comp_id square

namespace CoalgebraLiftOperation

variable {A} {f g g' : Arrow C}

/-- Naturality of canonical lifts in a full-algebra morphism. -/
lemma ofAlgebra_naturality_right {a : AlgebraOn A g} {b : AlgebraOn A g'}
    (θ : AlgebraHomOn A a b) (k : CoalgebraOn A f) (square : f ⟶ g) :
    (ofAlgebra a).lift k square ≫ θ.square.left =
      (ofAlgebra b).lift k (square ≫ θ.square) := by
  have h := congrArg Arrow.Hom.left θ.comm
  change A.fact.Z.map θ.square ≫ b.retractionMap = a.retractionMap ≫ θ.square.left at h
  change (k.sectionMap ≫ A.fact.Z.map square ≫ a.retractionMap) ≫ θ.square.left =
    k.sectionMap ≫ A.fact.Z.map (square ≫ θ.square) ≫ b.retractionMap
  rw [A.fact.Z.map_comp]
  simp only [Category.assoc]
  rw [← h]

/-- The lift from a first factor to the free algebra on that first factor is comultiplication. -/
@[simp] lemma freeOn_point_lift (f : Arrow C) :
    (ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).lift (cofreeCoalgebraOn A f)
      (A.fact.point.app (A.fact.lFun.obj f)) = (A.δ.app f).right := by
  let s : A.fact.Z.obj f ⟶ (A.fact.rFun.obj (A.fact.lFun.obj f)).left :=
    (A.δ.app f).right
  let m : (A.fact.rFun.obj (A.fact.lFun.obj f)).left ⟶
      A.fact.Z.obj (A.fact.rFun.obj (A.fact.lFun.obj f)) :=
    A.fact.Z.map (A.fact.point.app (A.fact.lFun.obj f))
  have h := congrArg Arrow.Hom.left (A.right_unit (A.fact.lFun.obj f))
  change m ≫ (freeAlgebraOn A (A.fact.lFun.obj f)).retractionMap = 𝟙 _ at h
  change s ≫ m ≫ (freeAlgebraOn A (A.fact.lFun.obj f)).retractionMap = s
  rw [h, Category.comp_id]

/-- The multiplication square for the free algebra on a first factor is the distributive-law
component. -/
@[simp] lemma freeOn_multiplicationSquare_point (f : Arrow C) :
    (ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).multiplicationSquare f
      (A.fact.point.app (A.fact.lFun.obj f)) = A.Δ.app f := by
  apply Arrow.hom_ext
  · rw [multiplicationSquare_left, freeOn_point_lift, A.Δ_left]
  · rw [multiplicationSquare_right]
    change (A.μ.app f).left ≫ 𝟙 _ = (A.Δ.app f).right
    rw [Category.comp_id, A.Δ_right]

/-- Condition (2.9) at the free algebra on a first factor is the left component of `Δ_μ`. -/
lemma freeOn_isCoherent_point (f : Arrow C) :
    (A.μ.app f).left ≫ (ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).lift
        (cofreeCoalgebraOn A f) (A.fact.point.app (A.fact.lFun.obj f)) =
      (ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).lift
        (cofreeCoalgebraOn A (A.fact.rFun.obj f))
        ((ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).multiplicationSquare f
          (A.fact.point.app (A.fact.lFun.obj f))) := by
  rw [freeOn_point_lift, freeOn_multiplicationSquare_point]
  change (A.μ.app f).left ≫ (A.δ.app f).right =
    (A.δ.app (A.fact.rFun.obj f)).right ≫ A.fact.Z.map (A.Δ.app f) ≫
      (A.μ.app (A.fact.lFun.obj f)).left
  have h := congrArg Arrow.Hom.left (A.Δ_μ f)
  simp only [Arrow.comp_left, lFun_map_left, rFun_map_left, A.Δ_left] at h
  exact h

/-- The multiplication square is natural in the universal free-algebra morphism. -/
@[simp] lemma multiplicationSquare_freeAlgebraHom {f g : Arrow C} (a : AlgebraOn A g)
    (square : A.fact.lFun.obj f ⟶ g) :
    (ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))).multiplicationSquare f
        (A.fact.point.app (A.fact.lFun.obj f)) ≫ (freeAlgebraHom A a square).square =
      (ofAlgebra a).multiplicationSquare f square := by
  apply Arrow.hom_ext
  · rw [freeOn_multiplicationSquare_point, multiplicationSquare_left]
    change (A.Δ.app f).left ≫ (freeAlgebraHom A a square).square.left =
      (ofAlgebra a).lift (cofreeCoalgebraOn A f) square
    rw [A.Δ_left, freeAlgebraHom_square]
    rfl
  · rw [freeOn_multiplicationSquare_point, multiplicationSquare_right, Arrow.comp_right,
      A.Δ_right]
    have h : (freeAlgebraHom A a square).square.right = square.right := by
      rw [freeAlgebraHom_square]
      change square.right ≫ a.str.right = square.right
      rw [a.str_right, Category.comp_id]
    exact congrArg (fun t ↦ (A.μ.app f).left ≫ t) h

/-- Every lifting operation induced by a full algebra is coherent. -/
theorem isCoherent_ofAlgebra (a : AlgebraOn A g) : (ofAlgebra a).IsCoherent := by
  intro f square
  let θ := freeAlgebraHom A a square
  let op₀ := ofAlgebra (freeAlgebraOn A (A.fact.lFun.obj f))
  let m : ((A.fact.rFun ⋙ A.fact.rFun).obj f).left ⟶ (A.fact.lFun.obj f).right :=
    (A.μ.app f).left
  have h₀ := congrArg (fun t ↦ t ≫ θ.square.left) (freeOn_isCoherent_point f)
  have h : m ≫
      (op₀.lift (cofreeCoalgebraOn A f) (A.fact.point.app (A.fact.lFun.obj f)) ≫
        θ.square.left) =
      op₀.lift (cofreeCoalgebraOn A (A.fact.rFun.obj f))
          (op₀.multiplicationSquare f (A.fact.point.app (A.fact.lFun.obj f))) ≫
        θ.square.left :=
    (Category.assoc _ _ _).symm.trans h₀
  dsimp only [op₀] at h
  rw [ofAlgebra_naturality_right θ (cofreeCoalgebraOn A f)
      (A.fact.point.app (A.fact.lFun.obj f)),
    ofAlgebra_naturality_right θ (cofreeCoalgebraOn A (A.fact.rFun.obj f))
      (op₀.multiplicationSquare f (A.fact.point.app (A.fact.lFun.obj f))),
    freeAlgebraHom_point, multiplicationSquare_freeAlgebraHom] at h
  exact h


end CoalgebraLiftOperation

namespace CoalgebraLiftOperation

variable {A}

/-- The identity coalgebra-lifting operation chooses the bottom of each square. -/
@[expose] def identityOperation (X : C) :
    CoalgebraLiftOperation A (Arrow.mk (𝟙 X)) where
  lift _ square := square.right
  fac_left _ square := square.w.symm.trans (Category.comp_id _)
  fac_right _ _ := Category.comp_id _
  naturality _ _ := rfl

/-- The identity lifting operation is coherent by computation. -/
lemma isCoherent_identityOperation (X : C) : (identityOperation (A := A) X).IsCoherent := by
  intro f square
  change (A.μ.app f).left ≫ square.right = (A.μ.app f).left ≫ square.right
  rfl

/-- The full algebra structure on an identity arrow selected by the identity lifting operation. -/
@[expose] def identityAlgebra (X : C) : AlgebraOn A (Arrow.mk (𝟙 X)) :=
  (identityOperation (A := A) X).toAlgebra (isCoherent_identityOperation (A := A) X)

/-- The vertical identity on an object is the full identity algebra on its identity arrow. -/
@[expose] def identityVerticalAlgebra (X : C) : VerticalAlgebra A X X where
  hom := 𝟙 X
  algebra := identityAlgebra (A := A) X

@[simp] lemma identityVerticalAlgebra_hom (X : C) :
    (identityVerticalAlgebra (A := A) X).hom = 𝟙 X := rfl

/-- The identity algebra has the second factor of the identity arrow as its retraction. -/
@[simp] lemma identityAlgebra_retractionMap (X : C) :
    (identityAlgebra (A := A) X).retractionMap = A.fact.p.app (Arrow.mk (𝟙 X)) := by
  rfl

end CoalgebraLiftOperation

/-- The identity morphism between full algebra structures on the same ordinary arrow. -/
@[expose] def AlgebraHomOn.id {f : Arrow C} (a : AlgebraOn A f) : AlgebraHomOn A a a where
  square := 𝟙 f
  comm := by simp

@[simp] lemma AlgebraHomOn.id_square {f : Arrow C} (a : AlgebraOn A f) :
    (AlgebraHomOn.id A a).square = 𝟙 f := rfl

end CategoryTheory.MorphismProperty.AlgebraicWFS
