/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.Order.ULift
public import TauCeti.CategoryTheory.Category.Cat.Presentable
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.SmallObject.LocallyPresentable

/-!
# Finite generators for the canonical model structure on categories

This file constructs the four elementary generating functors and proves their lifting
characterizations, following Charles Rezk, *A model category for categories*, Proposition 4.1.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat.Generating

open CategoryTheory Category Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The empty category in the universe of the ambient category of categories. -/
abbrev emptyCat : Cat.{v, v} := Cat.of (Discrete (ULift.{v} PEmpty))

/-- The point in the universe of the ambient category of categories. -/
abbrev pointCat : Cat.{v, v} := Cat.of (Discrete (ULift.{v} PUnit.{v + 1}))

/-- The discrete category on two points. -/
abbrev twoPointDiscreteCat : Cat.{v, v} := Cat.of (Discrete (ULift.{v} Bool))

/-- The arrow category `[1]`. -/
abbrev arrowCat : Cat.{v, v} := Cat.of (ULift.{v} (Fin 2))

section LiftedFinite

attribute [local instance] uliftCategory

/-- The category consisting of a parallel pair of arrows. -/
abbrev parallelPairCat : Cat.{v, v} :=
  Cat.of (ULiftHom.{v} (ULift.{v} WalkingParallelPair))

/-- The category with two objects and a unique isomorphism between them. -/
abbrev walkingIsoCat : Cat.{v, v} :=
  Cat.of (ULiftHom.{v} (ULift.{v} WalkingIso.{0}))

/-- Lift the parallel pair to the ambient universe. -/
def parallelPairUp : WalkingParallelPair ⥤ parallelPairCat.{v} :=
  (ULiftHomULiftCategory.equiv WalkingParallelPair).functor

/-- Forget the universe lifts on the parallel pair. -/
def parallelPairDown : parallelPairCat.{v} ⥤ WalkingParallelPair :=
  (ULiftHomULiftCategory.equiv WalkingParallelPair).inverse

/-- Lift the walking isomorphism to the ambient universe. -/
def walkingIsoUp : WalkingIso.{0} ⥤ walkingIsoCat.{v} :=
  (ULiftHomULiftCategory.equiv WalkingIso).functor

/-- Forget the universe lifts on the walking isomorphism. -/
def walkingIsoDown : walkingIsoCat.{v} ⥤ WalkingIso.{0} :=
  (ULiftHomULiftCategory.equiv WalkingIso).inverse

/-- The walking isomorphism is a finite category. -/
instance finCategoryWalkingIso : FinCategory WalkingIso where
  fintypeObj := Fintype.ofEquiv Bool WalkingIso.equivBool.symm
  fintypeHom _ _ := Fintype.ofFinite _

/-- The parallel pair is finitely presentable. -/
instance isFinitelyPresentable_parallelPairCat : IsFinitelyPresentable.{v} parallelPairCat.{v} :=
  isFinitelyPresentable_of_finCategory _

/-- The walking isomorphism is finitely presentable. -/
instance isFinitelyPresentable_walkingIsoCat : IsFinitelyPresentable.{v} walkingIsoCat.{v} :=
  isFinitelyPresentable_of_finCategory _

end LiftedFinite

/-- The unique point used to read off objects from functors. -/
def pointObj : pointCat.{v} := Discrete.mk (ULift.up PUnit.unit)

/-- The source of the nonidentity arrow in `[1]`. -/
def arrowZero : arrowCat.{v} := ULift.up (0 : Fin 2)

/-- The target of the nonidentity arrow in `[1]`. -/
def arrowOne : arrowCat.{v} := ULift.up (1 : Fin 2)

/-- The nonidentity arrow of `[1]`. -/
def arrowHom : (ULift.up.{v, 0} (0 : Fin 2) : ULift.{v} (Fin 2)) ⟶
    ULift.up.{v, 0} (1 : Fin 2) := homOfLE (by decide)

/-- Eliminate the two objects of the lifted arrow category. -/
def arrowObjRec {motive : ULift.{v} (Fin 2) → Sort*}
    (zero : motive (ULift.up.{v, 0} (0 : Fin 2)))
    (one : motive (ULift.up.{v, 0} (1 : Fin 2))) : ∀ x, motive x
  | ⟨0⟩ => zero
  | ⟨1⟩ => one

/-- Forget the universe lift on the arrow category. -/
def arrowCatDown : ULift.{v} (Fin 2) ⥤ Fin 2 where
  obj X := ULift.down X
  map f := homOfLE f.down.down

/-- Lift `[1]` to the ambient universe. -/
def arrowCatUp : Fin 2 ⥤ ULift.{v} (Fin 2) where
  obj X := ULift.up X
  map f := homOfLE f.down.down

/-- The nonidentity arrow before the universe lift. -/
def finTwoArrowHom : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The functor from the arrow category determined by an arrow. -/
def arrowFunctor {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) : arrowCat.{v} ⥤ C :=
  arrowCatDown ⋙ ComposableArrows.mk₁ f

/-- The arrow functor maps the generating arrow to the given arrow. -/
@[simp] lemma arrowFunctor_map {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).map arrowHom = f := rfl

/-- The arrow functor sends the source object to the arrow source. -/
@[simp] lemma arrowFunctor_obj_zero {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).obj arrowZero = X := rfl

/-- The arrow functor sends the target object to the arrow target. -/
@[simp] lemma arrowFunctor_obj_one {C : Cat.{v, v}} {X Y : C} (f : X ⟶ Y) :
    (arrowFunctor f).obj arrowOne = Y := rfl

/-- The functor from the point determined by an object. -/
def pointFunctor {C : Cat.{v, v}} (X : C) : pointCat.{v} ⥤ C :=
  (Functor.const _).obj X

/-- The functor from the discrete pair determined by two objects. -/
def twoPointFunctor {C : Cat.{v, v}} (X Y : C) : twoPointDiscreteCat.{v} ⥤ C :=
  Discrete.functor (fun b => if b.down then Y else X)

/-- The first point of the discrete pair. -/
def twoPointZero : twoPointDiscreteCat.{v} := Discrete.mk (ULift.up false)

/-- The second point of the discrete pair. -/
def twoPointOne : twoPointDiscreteCat.{v} := Discrete.mk (ULift.up true)

/-- The discrete-pair functor sends the first point to the first object. -/
@[simp] lemma twoPointFunctor_obj_zero {C : Cat.{v, v}} (X Y : C) :
    (twoPointFunctor X Y).obj twoPointZero = X := rfl

/-- The discrete-pair functor sends the second point to the second object. -/
@[simp] lemma twoPointFunctor_obj_one {C : Cat.{v, v}} (X Y : C) :
    (twoPointFunctor X Y).obj twoPointOne = Y := rfl

/-- The unique functor from the empty category to an arbitrary category. -/
def emptyFunctor (C : Cat.{v, v}) : emptyCat.{v} ⥤ C :=
  Discrete.functor (fun x => x.down.elim)

/-- Two functors out of the empty category are equal. -/
lemma emptyFunctor_ext {C : Cat.{v, v}} (F G : emptyCat.{v} ⥤ C) : F = G :=
  Discrete.functor_ext (fun x => x.down.elim)

/-- The inclusion of the empty category into the point. -/
def emptyToPoint : emptyCat.{v} ⟶ pointCat.{v} := (emptyFunctor pointCat).toCatHom

/-- The inclusion of the discrete pair into the arrow category. -/
def twoPointToArrow : twoPointDiscreteCat.{v} ⟶ arrowCat.{v} :=
  (twoPointFunctor arrowZero arrowOne).toCatHom

/-- The source object in the lifted parallel pair. -/
def parallelPairZero : parallelPairCat.{v} := parallelPairUp.obj WalkingParallelPair.zero

/-- The target object in the lifted parallel pair. -/
def parallelPairOne : parallelPairCat.{v} := parallelPairUp.obj WalkingParallelPair.one

/-- The first arrow in the lifted parallel pair. -/
def parallelPairLeft : parallelPairZero.{v} ⟶ parallelPairOne.{v} :=
  parallelPairUp.map WalkingParallelPairHom.left

/-- The second arrow in the lifted parallel pair. -/
def parallelPairRight : parallelPairZero.{v} ⟶ parallelPairOne.{v} :=
  parallelPairUp.map WalkingParallelPairHom.right

/-- The functor from the parallel pair determined by two arrows. -/
def parallelPairFunctor {C : Cat.{v, v}} {X Y : C} (f g : X ⟶ Y) :
    parallelPairCat.{v} ⥤ C := parallelPairDown ⋙ Limits.parallelPair f g

/-- The parallel-pair functor sends the common source to the arrow source. -/
@[simp] lemma parallelPairFunctor_obj_zero {C : Cat.{v, v}} {X Y : C} (f g : X ⟶ Y) :
    (parallelPairFunctor f g).obj parallelPairZero = X := rfl

/-- The parallel-pair functor sends the common target to the arrow target. -/
@[simp] lemma parallelPairFunctor_obj_one {C : Cat.{v, v}} {X Y : C} (f g : X ⟶ Y) :
    (parallelPairFunctor f g).obj parallelPairOne = Y := rfl

/-- The parallel-pair functor sends the first arrow to the first given arrow. -/
@[simp] lemma parallelPairFunctor_map_left {C : Cat.{v, v}} {X Y : C} (f g : X ⟶ Y) :
    (parallelPairFunctor f g).map parallelPairLeft = f := rfl

/-- The parallel-pair functor sends the second arrow to the second given arrow. -/
@[simp] lemma parallelPairFunctor_map_right {C : Cat.{v, v}} {X Y : C} (f g : X ⟶ Y) :
    (parallelPairFunctor f g).map parallelPairRight = g := rfl

/-- The functor from the parallel pair to the arrow category identifying the two arrows. -/
def parallelPairToArrow : parallelPairCat.{v} ⟶ arrowCat.{v} :=
  (parallelPairFunctor (C := arrowCat.{v}) arrowHom arrowHom).toCatHom

/-- The source object in the lifted walking isomorphism. -/
def walkingIsoZero : walkingIsoCat.{v} := walkingIsoUp.obj WalkingIso.zero.{0}

/-- The target object in the lifted walking isomorphism. -/
def walkingIsoOne : walkingIsoCat.{v} := walkingIsoUp.obj WalkingIso.one.{0}

/-- The lifted walking isomorphism. -/
def walkingIsoIso : walkingIsoZero.{v} ≅ walkingIsoOne.{v} :=
  walkingIsoUp.mapIso WalkingIso.iso.{0}

/-- The forward arrow of the lifted walking isomorphism. -/
def walkingIsoHom : walkingIsoZero.{v} ⟶ walkingIsoOne.{v} := walkingIsoIso.hom

/-- The backward arrow of the lifted walking isomorphism. -/
def walkingIsoInv : walkingIsoOne.{v} ⟶ walkingIsoZero.{v} := walkingIsoIso.inv

/-- The functor from the walking isomorphism determined by an isomorphism. -/
def walkingIsoFunctor {C : Cat.{v, v}} {X Y : C} (e : X ≅ Y) :
    walkingIsoCat.{v} ⥤ C := walkingIsoDown ⋙ WalkingIso.fromIso.{0} e

/-- The walking-isomorphism functor sends the source to the isomorphism source. -/
@[simp] lemma walkingIsoFunctor_obj_zero {C : Cat.{v, v}} {X Y : C} (e : X ≅ Y) :
    (walkingIsoFunctor e).obj walkingIsoZero = X := rfl

/-- The walking-isomorphism functor sends the target to the isomorphism target. -/
@[simp] lemma walkingIsoFunctor_obj_one {C : Cat.{v, v}} {X Y : C} (e : X ≅ Y) :
    (walkingIsoFunctor e).obj walkingIsoOne = Y := rfl

/-- The walking-isomorphism functor sends the forward arrow to `e.hom`. -/
@[simp] lemma walkingIsoFunctor_map_hom {C : Cat.{v, v}} {X Y : C} (e : X ≅ Y) :
    (walkingIsoFunctor e).map walkingIsoHom = e.hom := rfl

/-- The walking-isomorphism functor sends the backward arrow to `e.inv`. -/
@[simp] lemma walkingIsoFunctor_map_inv {C : Cat.{v, v}} {X Y : C} (e : X ≅ Y) :
    (walkingIsoFunctor e).map walkingIsoInv = e.inv := rfl

/-- The inclusion of the point at the source of the walking isomorphism. -/
def pointToWalkingIso : pointCat.{v} ⟶ walkingIsoCat.{v} :=
  (pointFunctor walkingIsoZero).toCatHom

/-- The empty category is finitely presentable. -/
instance isFinitelyPresentable_emptyCat : IsFinitelyPresentable.{v} emptyCat.{v} := inferInstance
/-- The point is finitely presentable. -/
instance isFinitelyPresentable_pointCat : IsFinitelyPresentable.{v} pointCat.{v} := inferInstance
/-- The discrete pair is finitely presentable. -/
instance isFinitelyPresentable_twoPointDiscreteCat :
    IsFinitelyPresentable.{v} twoPointDiscreteCat.{v} := inferInstance
/-- The arrow category is finitely presentable. -/
instance isFinitelyPresentable_arrowCat : IsFinitelyPresentable.{v} arrowCat.{v} := inferInstance


end CategoryTheory.Cat.Generating

public section

namespace CategoryTheory.Cat.Generating

open CategoryTheory Category Limits

/-- A functor out of the point is determined by its object. -/
lemma pointFunctor_ext {C : Cat.{v, v}} (F : pointCat.{v} ⥤ C) :
    pointFunctor (F.obj pointObj) = F := by
  refine Functor.ext (fun x => ?_) ?_
  · rcases x with ⟨x⟩
    cases x
    rfl
  · intro x y f
    cases f
    rename_i down
    cases down
    cat_disch

/-- A functor out of the discrete pair is determined by its two objects. -/
lemma twoPointFunctor_ext {C : Cat.{v, v}} (F : twoPointDiscreteCat.{v} ⥤ C) :
    twoPointFunctor (F.obj twoPointZero) (F.obj twoPointOne) = F := by
  apply Discrete.functor_ext
  rintro ⟨b⟩
  cases b <;> rfl

/-- The lifted-arrow down and up functors form a strict identity. -/
private lemma arrowCatUp_down : arrowCatUp.{v} ⋙ arrowCatDown.{v} = 𝟭 _ := by
  apply Functor.ext (fun _ => rfl)

/-- A functor out of `[1]` is determined by the nonidentity arrow. -/
lemma arrowFunctor_ext {C : Cat.{v, v}} (F : arrowCat.{v} ⥤ C) :
    arrowFunctor (F.map arrowHom) = F := by
  have h : ComposableArrows.mk₁ (F.map arrowHom) = arrowCatUp ⋙ F :=
    ComposableArrows.mk₁_hom (arrowCatUp ⋙ F)
  have h' : arrowCatUp ⋙ arrowFunctor (F.map arrowHom) = arrowCatUp ⋙ F := by
    rw [arrowFunctor, ← Functor.assoc, arrowCatUp_down, Functor.id_comp]
    exact h
  apply Functor.hext
  · intro x
    exact Functor.congr_obj h' (arrowCatDown.obj x)
  · intro X Y f
    exact congr_arg_heq (fun K : Fin 2 ⥤ C => K.map (arrowCatDown.map f)) h'


/-- Precomposition with an equality transport does not change an arrow functor. -/
private lemma arrowFunctor_eqToHom_comp {C : Cat.{v, v}} {X' X Y : C}
    (h : X' = X) (f : X ⟶ Y) : arrowFunctor (eqToHom h ≫ f) = arrowFunctor f := by
  cases h
  simp

/-- Postcomposition with an equality transport does not change an arrow functor. -/
private lemma arrowFunctor_comp_eqToHom {C : Cat.{v, v}} {X Y Y' : C}
    (f : X ⟶ Y) (h : Y = Y') : arrowFunctor (f ≫ eqToHom h) = arrowFunctor f := by
  cases h
  simp

/-- The arrow functor determined by the transported generating arrow is the original functor. -/
private lemma arrowFunctor_eq_of_obj {C : Cat.{v, v}} (F : arrowCat.{v} ⥤ C)
    {X Y : C} (h₀ : X = F.obj (ULift.up.{v, 0} (0 : Fin 2)))
    (h₁ : Y = F.obj (ULift.up.{v, 0} (1 : Fin 2))) :
    arrowFunctor (eqToHom h₀ ≫ F.map arrowHom ≫ eqToHom h₁.symm) = F := by
  rw [arrowFunctor_eqToHom_comp, arrowFunctor_comp_eqToHom, arrowFunctor_ext]

/-- The parallel-pair up and down functors form a strict identity. -/
private lemma parallelPairUp_down : parallelPairUp.{v} ⋙ parallelPairDown.{v} = 𝟭 _ := by
  apply Functor.ext (fun _ => rfl)

/-- A functor out of the parallel pair is determined by its two arrows. -/
lemma parallelPairFunctor_ext {C : Cat.{v, v}} (F : parallelPairCat.{v} ⥤ C) :
    parallelPairFunctor (F.map parallelPairLeft) (F.map parallelPairRight) = F := by
  have h : Limits.parallelPair (F.map parallelPairLeft) (F.map parallelPairRight) =
      parallelPairUp ⋙ F :=
    Functor.ext_of_iso (Limits.diagramIsoParallelPair (parallelPairUp ⋙ F)).symm
      (fun j => by cases j <;> rfl)
  have h' : parallelPairUp ⋙
      parallelPairFunctor (F.map parallelPairLeft) (F.map parallelPairRight) =
      parallelPairUp ⋙ F := by
    rw [parallelPairFunctor, ← Functor.assoc, parallelPairUp_down, Functor.id_comp]
    exact h
  apply Functor.hext
  · intro x
    exact Functor.congr_obj h' (parallelPairDown.obj x)
  · intro X Y f
    exact congr_arg_heq (fun K : WalkingParallelPair ⥤ C => K.map (parallelPairDown.map f)) h'


/-- The walking-isomorphism up and down functors form a strict identity. -/
private lemma walkingIsoUp_down : walkingIsoUp.{v} ⋙ walkingIsoDown.{v} = 𝟭 _ := by
  apply Functor.ext (fun _ => rfl)

/-- A functor out of the walking isomorphism is determined by its isomorphism. -/
lemma walkingIsoFunctor_ext {C : Cat.{v, v}} (F : walkingIsoCat.{v} ⥤ C) :
    walkingIsoFunctor (F.mapIso walkingIsoIso) = F := by
  have h : WalkingIso.fromIso.{0} (F.mapIso walkingIsoIso) = walkingIsoUp ⋙ F :=
    WalkingIso.equiv.left_inv (walkingIsoUp ⋙ F)
  have h' : walkingIsoUp ⋙ walkingIsoFunctor (F.mapIso walkingIsoIso) = walkingIsoUp ⋙ F := by
    rw [walkingIsoFunctor, ← Functor.assoc, walkingIsoUp_down, Functor.id_comp]
    exact h
  apply Functor.hext
  · intro x
    exact Functor.congr_obj h' (walkingIsoDown.obj x)
  · intro X Y f
    exact congr_arg_heq (fun K : WalkingIso.{0} ⥤ C => K.map (walkingIsoDown.map f)) h'


/-- Precomposition with an equality isomorphism does not change a walking-isomorphism functor. -/
private lemma walkingIsoFunctor_eqToIso_comp {C : Cat.{v, v}} {X' X Y : C}
    (h : X' = X) (e : X ≅ Y) :
    walkingIsoFunctor (eqToIso h ≪≫ e) = walkingIsoFunctor e := by
  cases h
  simp

/-- Postcomposition with an equality isomorphism does not change a walking-isomorphism functor. -/
private lemma walkingIsoFunctor_comp_eqToIso {C : Cat.{v, v}} {X Y Y' : C}
    (e : X ≅ Y) (h : Y = Y') :
    walkingIsoFunctor (e ≪≫ eqToIso h) = walkingIsoFunctor e := by
  cases h
  simp

/-- The walking-isomorphism functor determined by the transported isomorphism is the
original functor. -/
private lemma walkingIsoFunctor_eq_of_obj {C : Cat.{v, v}} (F : walkingIsoCat.{v} ⥤ C)
    {X Y : C} (h₀ : X = F.obj walkingIsoZero) (h₁ : Y = F.obj walkingIsoOne) :
    walkingIsoFunctor (eqToIso h₀ ≪≫ F.mapIso walkingIsoIso ≪≫ eqToIso h₁.symm) = F := by
  with_unfolding_all rw [walkingIsoFunctor_eqToIso_comp, walkingIsoFunctor_comp_eqToIso,
    walkingIsoFunctor_ext]

/-- Postcomposition evaluates a point functor at the image object. -/
@[simp] lemma pointFunctor_comp {X Y : Cat.{v, v}} (p : X ⟶ Y) (A : X) :
    (pointFunctor A).toCatHom ≫ p = (pointFunctor (p.toFunctor.obj A)).toCatHom :=
  Cat.Hom.ext (pointFunctor_ext (pointFunctor A ⋙ p.toFunctor)).symm

/-- Postcomposition evaluates a discrete-pair functor at the image objects. -/
@[simp] lemma twoPointFunctor_comp {X Y : Cat.{v, v}} (p : X ⟶ Y) (A B : X) :
    (twoPointFunctor A B).toCatHom ≫ p =
      (twoPointFunctor (p.toFunctor.obj A) (p.toFunctor.obj B)).toCatHom :=
  Cat.Hom.ext (twoPointFunctor_ext (twoPointFunctor A B ⋙ p.toFunctor)).symm

/-- Postcomposition maps the arrow determining an arrow functor. -/
@[simp] lemma arrowFunctor_comp {X Y : Cat.{v, v}} (p : X ⟶ Y) {A B : X} (f : A ⟶ B) :
    (arrowFunctor f).toCatHom ≫ p = (arrowFunctor (p.toFunctor.map f)).toCatHom :=
  Cat.Hom.ext (arrowFunctor_ext (arrowFunctor f ⋙ p.toFunctor)).symm

/-- Postcomposition maps both arrows determining a parallel-pair functor. -/
@[simp] lemma parallelPairFunctor_comp {X Y : Cat.{v, v}} (p : X ⟶ Y)
    {A B : X} (f g : A ⟶ B) :
    (parallelPairFunctor f g).toCatHom ≫ p =
      (parallelPairFunctor (p.toFunctor.map f) (p.toFunctor.map g)).toCatHom :=
  Cat.Hom.ext (parallelPairFunctor_ext (parallelPairFunctor f g ⋙ p.toFunctor)).symm

/-- Postcomposition maps the isomorphism determining a walking-isomorphism functor. -/
@[simp] lemma walkingIsoFunctor_comp {X Y : Cat.{v, v}} (p : X ⟶ Y)
    {A B : X} (e : A ≅ B) :
    (walkingIsoFunctor e).toCatHom ≫ p =
      (walkingIsoFunctor (p.toFunctor.mapIso e)).toCatHom :=
  Cat.Hom.ext (walkingIsoFunctor_ext (walkingIsoFunctor e ⋙ p.toFunctor)).symm

/-- The discrete-pair generator followed by an arrow functor is the corresponding pair functor. -/
@[simp] lemma twoPointToArrow_arrowFunctor {C : Cat.{v, v}} {A B : C} (f : A ⟶ B) :
    twoPointToArrow ≫ (arrowFunctor f).toCatHom = (twoPointFunctor A B).toCatHom := by
  change (twoPointFunctor arrowZero arrowOne).toCatHom ≫ (arrowFunctor f).toCatHom = _
  rw [twoPointFunctor_comp]
  rfl

/-- The parallel-pair generator followed by an arrow functor identifies both arrows. -/
@[simp] lemma parallelPairToArrow_arrowFunctor {C : Cat.{v, v}} {A B : C} (f : A ⟶ B) :
    parallelPairToArrow ≫ (arrowFunctor f).toCatHom = (parallelPairFunctor f f).toCatHom := by
  change (parallelPairFunctor (C := arrowCat.{v}) arrowHom arrowHom).toCatHom ≫
    (arrowFunctor f).toCatHom = _
  rw [parallelPairFunctor_comp]
  rfl

/-- The point generator followed by a walking-isomorphism functor selects its source. -/
@[simp] lemma pointToWalkingIso_walkingIsoFunctor {C : Cat.{v, v}} {A B : C} (e : A ≅ B) :
    pointToWalkingIso ≫ (walkingIsoFunctor e).toCatHom = (pointFunctor A).toCatHom := by
  change (pointFunctor walkingIsoZero).toCatHom ≫ (walkingIsoFunctor e).toCatHom = _
  rw [pointFunctor_comp]
  rfl


/-- An arrow-shaped lift gives a preimage with the required image. -/
private lemma exists_map_eq_of_arrow_lift {X Y : Cat.{v, v}} (p : X ⟶ Y)
    {A B : X} (f : p.toFunctor.obj A ⟶ p.toFunctor.obj B) (L : arrowCat.{v} ⥤ X)
    (h₀ : L.obj arrowZero = A) (h₁ : L.obj arrowOne = B)
    (hR : L.toCatHom ≫ p = (arrowFunctor f).toCatHom) :
    ∃ g : A ⟶ B, p.toFunctor.map g = f := by
  let g := eqToHom h₀.symm ≫ L.map arrowHom ≫ eqToHom h₁
  have hL : (arrowFunctor g).toCatHom = L.toCatHom :=
    Cat.Hom.ext (arrowFunctor_eq_of_obj L h₀.symm h₁.symm)
  have hcomp : (arrowFunctor (p.toFunctor.map g)).toCatHom = (arrowFunctor f).toCatHom := by
    rw [← arrowFunctor_comp p g, hL, hR]
  refine ⟨g, ?_⟩
  have hm := congr_arg_heq (fun K : arrowCat.{v} ⥤ Y => K.map arrowHom)
    (congrArg Cat.Hom.toFunctor hcomp)
  change p.toFunctor.map g ≍ f at hm
  exact eq_of_heq hm

/-- A lift of a parallel pair identifies the two arrows. -/
private lemma eq_of_parallelPair_lift {X : Cat.{v, v}} {A B : X} (f g : A ⟶ B)
    (L : arrowCat.{v} ⥤ X)
    (hL : parallelPairToArrow ≫ L.toCatHom = (parallelPairFunctor f g).toCatHom) : f = g := by
  have hf := congr_arg_heq (fun K : parallelPairCat.{v} ⥤ X => K.map parallelPairLeft)
    (congrArg Cat.Hom.toFunctor hL)
  change L.map arrowHom ≍ f at hf
  have hg := congr_arg_heq (fun K : parallelPairCat.{v} ⥤ X => K.map parallelPairRight)
    (congrArg Cat.Hom.toFunctor hL)
  change L.map arrowHom ≍ g at hg
  exact eq_of_heq (hf.symm.trans hg)

/-- A walking-isomorphism-shaped lift gives an isomorphic lift of the base isomorphism. -/
private lemma exists_isoLift_of_walkingIso_lift {X Y : Cat.{v, v}} (p : X ⟶ Y)
    {a : X} {S : Y} (e : p.toFunctor.obj a ≅ S) (L : walkingIsoCat.{v} ⥤ X)
    (h₀ : L.obj walkingIsoZero = a)
    (hR : L.toCatHom ≫ p = (walkingIsoFunctor e).toCatHom) :
    ∃ (b : X) (φ : a ≅ b), p.toFunctor.IsHomLift e.hom φ.hom := by
  have h₁ : p.toFunctor.obj (L.obj walkingIsoOne) = S :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hR) walkingIsoOne
  have hm := congr_arg_heq (fun K : walkingIsoCat.{v} ⥤ Y => K.map walkingIsoHom)
    (congrArg Cat.Hom.toFunctor hR)
  change p.toFunctor.map (L.map walkingIsoHom) ≍ e.hom at hm
  refine ⟨L.obj walkingIsoOne, eqToIso h₀.symm ≪≫ L.mapIso walkingIsoIso, ?_⟩
  apply IsHomLift.of_fac p.toFunctor e.hom _ rfl h₁
  apply (conj_eqToHom_iff_heq _ _ rfl h₁.symm).2
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  rw [p.toFunctor.map_comp, eqToHom_map]
  -- Expose the forward component of the mapped walking isomorphism.
  simp only [heq_eqToHom_comp_iff]
  -- Identify the forward component with the named walking-isomorphism arrow.
  change e.hom ≍ p.toFunctor.map (L.map walkingIsoHom)
  exact hm.symm

/-- Lifting against the empty-to-point inclusion is exactly surjectivity on objects. -/
theorem hasLiftingProperty_emptyToPoint_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    HasLiftingProperty emptyToPoint p ↔ Function.Surjective p.toFunctor.obj := by
  constructor
  · intro hp d
    let _ := hp
    let sq : CommSq (emptyFunctor X).toCatHom emptyToPoint p (pointFunctor d).toCatHom :=
      ⟨Cat.Hom.ext (emptyFunctor_ext _ _)⟩
    refine ⟨sq.lift.toFunctor.obj pointObj, ?_⟩
    exact Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_right) pointObj
  · intro hp
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨x, hx⟩ := hp (b.toFunctor.obj pointObj)
    refine CommSq.HasLift.mk'
      { l := (pointFunctor x).toCatHom
        fac_left := Cat.Hom.ext (emptyFunctor_ext _ _)
        fac_right := ?_ }
    rw [pointFunctor_comp]
    apply Cat.Hom.ext
    apply Discrete.functor_ext
    rintro ⟨u⟩
    cases u
    exact hx

/-- Lifting against the discrete-pair inclusion is exactly fullness. -/
theorem hasLiftingProperty_twoPointToArrow_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    HasLiftingProperty twoPointToArrow p ↔ p.toFunctor.Full := by
  constructor
  · intro hp
    let _ := hp
    refine ⟨fun {A B} f => ?_⟩
    let sq : CommSq (twoPointFunctor A B).toCatHom twoPointToArrow p
        (arrowFunctor f).toCatHom := ⟨by
      rw [twoPointToArrow_arrowFunctor, twoPointFunctor_comp]⟩
    exact exists_map_eq_of_arrow_lift p f sq.lift.toFunctor
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) twoPointZero)
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) twoPointOne) sq.fac_right
  · intro hp
    refine ⟨fun {t b} sq => ?_⟩
    have hcomm := congrArg Cat.Hom.toFunctor sq.w
    have h₀ : p.toFunctor.obj (t.toFunctor.obj twoPointZero) =
        b.toFunctor.obj arrowZero := Functor.congr_obj hcomm twoPointZero
    have h₁ : p.toFunctor.obj (t.toFunctor.obj twoPointOne) =
        b.toFunctor.obj arrowOne := Functor.congr_obj hcomm twoPointOne
    let f := eqToHom h₀ ≫ b.toFunctor.map arrowHom ≫ eqToHom h₁.symm
    obtain ⟨g, hg⟩ := hp.map_surjective f
    refine CommSq.HasLift.mk'
      { l := (arrowFunctor g).toCatHom, fac_left := ?_, fac_right := ?_ }
    · calc
        twoPointToArrow ≫ (arrowFunctor g).toCatHom = (twoPointFunctor _ _).toCatHom :=
          twoPointToArrow_arrowFunctor g
        _ = t := Cat.Hom.ext (twoPointFunctor_ext t.toFunctor)
    · calc
        (arrowFunctor g).toCatHom ≫ p = (arrowFunctor (p.toFunctor.map g)).toCatHom :=
          arrowFunctor_comp p g
        _ = (arrowFunctor f).toCatHom := by rw [hg]
        _ = b := Cat.Hom.ext (arrowFunctor_eq_of_obj b.toFunctor h₀ h₁)

/-- Lifting against the parallel-pair quotient map is exactly faithfulness. -/
theorem hasLiftingProperty_parallelPairToArrow_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    HasLiftingProperty parallelPairToArrow p ↔ p.toFunctor.Faithful := by
  constructor
  · intro hp
    let _ := hp
    refine ⟨fun {A B} f g hfg => ?_⟩
    let sq : CommSq (parallelPairFunctor f g).toCatHom parallelPairToArrow p
        (arrowFunctor (p.toFunctor.map f)).toCatHom := ⟨by
      rw [parallelPairToArrow_arrowFunctor, parallelPairFunctor_comp, hfg]⟩
    exact eq_of_parallelPair_lift f g sq.lift.toFunctor sq.fac_left
  · intro hp
    refine ⟨fun {t b} sq => ?_⟩
    have hcomm := congrArg Cat.Hom.toFunctor sq.w
    have h₀ : p.toFunctor.obj (t.toFunctor.obj parallelPairZero) =
        b.toFunctor.obj arrowZero := Functor.congr_obj hcomm parallelPairZero
    have h₁ : p.toFunctor.obj (t.toFunctor.obj parallelPairOne) =
        b.toFunctor.obj arrowOne := Functor.congr_obj hcomm parallelPairOne
    have hf := congr_arg_heq (fun K : parallelPairCat.{v} ⥤ Y => K.map parallelPairLeft) hcomm
    change p.toFunctor.map (t.toFunctor.map parallelPairLeft) ≍ b.toFunctor.map arrowHom at hf
    have hg := congr_arg_heq (fun K : parallelPairCat.{v} ⥤ Y => K.map parallelPairRight) hcomm
    change p.toFunctor.map (t.toFunctor.map parallelPairRight) ≍ b.toFunctor.map arrowHom at hg
    have hfg : t.toFunctor.map parallelPairLeft = t.toFunctor.map parallelPairRight :=
      hp.map_injective (eq_of_heq (hf.trans hg.symm))
    have hf' : p.toFunctor.map (t.toFunctor.map parallelPairLeft) =
        eqToHom h₀ ≫ b.toFunctor.map arrowHom ≫ eqToHom h₁.symm :=
      (conj_eqToHom_iff_heq _ _ h₀ h₁).2 hf
    refine CommSq.HasLift.mk'
      { l := (arrowFunctor (t.toFunctor.map parallelPairLeft)).toCatHom
        fac_left := ?_, fac_right := ?_ }
    · calc
        parallelPairToArrow ≫ (arrowFunctor (t.toFunctor.map parallelPairLeft)).toCatHom =
            (parallelPairFunctor _ _).toCatHom := parallelPairToArrow_arrowFunctor _
        _ = (parallelPairFunctor (t.toFunctor.map parallelPairLeft)
            (t.toFunctor.map parallelPairRight)).toCatHom := by rw [hfg]
        _ = t := Cat.Hom.ext (parallelPairFunctor_ext t.toFunctor)
    · calc
        (arrowFunctor (t.toFunctor.map parallelPairLeft)).toCatHom ≫ p =
            (arrowFunctor (p.toFunctor.map (t.toFunctor.map parallelPairLeft))).toCatHom :=
          arrowFunctor_comp p _
        _ = b := by
          apply Cat.Hom.ext
          rw [hf']
          exact arrowFunctor_eq_of_obj b.toFunctor h₀ h₁

/-- Lifting against the point-to-walking-isomorphism inclusion is exactly being an
isofibration. -/
theorem hasLiftingProperty_pointToWalkingIso_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    HasLiftingProperty pointToWalkingIso p ↔ p.toFunctor.IsIsofibration := by
  constructor
  · intro hp
    let _ := hp
    apply Functor.IsIsofibration.of_exists_iso_lift_dom
    intro a S e
    let sq : CommSq (pointFunctor a).toCatHom pointToWalkingIso p
        (walkingIsoFunctor e).toCatHom := ⟨by
      rw [pointToWalkingIso_walkingIsoFunctor, pointFunctor_comp]⟩
    exact exists_isoLift_of_walkingIso_lift p e sq.lift.toFunctor
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) pointObj) sq.fac_right
  · intro hp
    let _ := hp
    refine ⟨fun {t b} sq => ?_⟩
    have hcomm := congrArg Cat.Hom.toFunctor sq.w
    have h₀ : p.toFunctor.obj (t.toFunctor.obj pointObj) =
        b.toFunctor.obj walkingIsoZero := Functor.congr_obj hcomm pointObj
    let e : p.toFunctor.obj (t.toFunctor.obj pointObj) ≅ b.toFunctor.obj walkingIsoOne :=
      eqToIso h₀ ≪≫ b.toFunctor.mapIso walkingIsoIso
    obtain ⟨c, φ, hφ⟩ := Functor.IsIsofibration.exists_iso_lift_dom p.toFunctor rfl e
    let _ := hφ
    have h₁ : p.toFunctor.obj c = b.toFunctor.obj walkingIsoOne :=
      IsHomLift.codomain_eq p.toFunctor e.hom φ.hom
    have he : p.toFunctor.mapIso φ =
        eqToIso h₀ ≪≫ b.toFunctor.mapIso walkingIsoIso ≪≫ eqToIso h₁.symm := by
      apply Iso.ext
      simpa [e, Category.assoc] using (IsHomLift.fac' p.toFunctor e.hom φ.hom)
    refine CommSq.HasLift.mk'
      { l := (walkingIsoFunctor φ).toCatHom, fac_left := ?_, fac_right := ?_ }
    · calc
        pointToWalkingIso ≫ (walkingIsoFunctor φ).toCatHom = (pointFunctor _).toCatHom :=
          pointToWalkingIso_walkingIsoFunctor φ
        _ = t := Cat.Hom.ext (pointFunctor_ext t.toFunctor)
    · calc
        (walkingIsoFunctor φ).toCatHom ≫ p =
            (walkingIsoFunctor (p.toFunctor.mapIso φ)).toCatHom := walkingIsoFunctor_comp p φ
        _ = (walkingIsoFunctor (eqToIso h₀ ≪≫ b.toFunctor.mapIso walkingIsoIso ≪≫
            eqToIso h₁.symm)).toCatHom := by rw [he]
        _ = b := Cat.Hom.ext (walkingIsoFunctor_eq_of_obj b.toFunctor h₀ h₁)

/-- The three generators whose right lifting class is the trivial fibrations. -/
inductive CofibrationGenerator : Type
  | empty
  | pair
  | parallel
  deriving DecidableEq

/-- The three cofibration generators form a finite type. -/
instance fintypeCofibrationGenerator : Fintype CofibrationGenerator where
  elems := {.empty, .pair, .parallel}
  complete := by intro x; cases x <;> simp

namespace CofibrationGenerator

/-- The source of a cofibration generator. -/
def source : CofibrationGenerator → Cat.{v, v}
  | .empty => emptyCat
  | .pair => twoPointDiscreteCat
  | .parallel => parallelPairCat

/-- The target of a cofibration generator. -/
def target : CofibrationGenerator → Cat.{v, v}
  | .empty => pointCat
  | .pair => arrowCat
  | .parallel => arrowCat

/-- The underlying functor of a cofibration generator. -/
def map : (i : CofibrationGenerator) → source.{v} i ⟶ target.{v} i
  | .empty => emptyToPoint
  | .pair => twoPointToArrow
  | .parallel => parallelPairToArrow

/-- Every generator has a finitely presentable source. -/
instance finitelyPresentable_source (i : CofibrationGenerator) :
    IsFinitelyPresentable.{v} (source.{v} i) := by
  cases i with
  | empty => change IsFinitelyPresentable emptyCat; infer_instance
  | pair => change IsFinitelyPresentable twoPointDiscreteCat; infer_instance
  | parallel => change IsFinitelyPresentable parallelPairCat; infer_instance

end CofibrationGenerator

/-- The small family of generators for the cofibrations. -/
def cofibrationGenerators : MorphismProperty Cat.{v, v} :=
  .ofHoms CofibrationGenerator.map

/-- The small family of generators for the trivial cofibrations. -/
def fibrationGenerators : MorphismProperty Cat.{v, v} :=
  .single pointToWalkingIso

/-- The empty-to-point inclusion is a cofibration generator. -/
lemma emptyToPoint_mem_cofibrationGenerators : cofibrationGenerators.{v} emptyToPoint := by
  unfold cofibrationGenerators
  exact MorphismProperty.ofHoms.mk CofibrationGenerator.empty

/-- The discrete-pair inclusion is a cofibration generator. -/
lemma twoPointToArrow_mem_cofibrationGenerators : cofibrationGenerators.{v} twoPointToArrow := by
  unfold cofibrationGenerators
  exact MorphismProperty.ofHoms.mk CofibrationGenerator.pair

/-- The parallel-pair quotient is a cofibration generator. -/
lemma parallelPairToArrow_mem_cofibrationGenerators :
    cofibrationGenerators.{v} parallelPairToArrow := by
  unfold cofibrationGenerators
  exact MorphismProperty.ofHoms.mk CofibrationGenerator.parallel

/-- The point-to-walking-isomorphism inclusion is a fibration generator. -/
lemma pointToWalkingIso_mem_fibrationGenerators : fibrationGenerators.{v} pointToWalkingIso := by
  unfold fibrationGenerators
  exact MorphismProperty.ofHoms.mk Unit.unit

/-- The cofibration generators form a small family. -/
instance isSmall_cofibrationGenerators : MorphismProperty.IsSmall.{v} cofibrationGenerators := by
  let _ : Small.{v} CofibrationGenerator := small_lift _
  unfold cofibrationGenerators
  infer_instance

/-- The fibration generators form a small family. -/
instance isSmall_fibrationGenerators : MorphismProperty.IsSmall.{v} fibrationGenerators := by
  let _ : Small.{v} Unit := small_lift _
  unfold fibrationGenerators
  infer_instance

/-- The cofibration generators admit the small object argument. -/
instance hasSmallObjectArgument_cofibrationGenerators :
    MorphismProperty.HasSmallObjectArgument.{v} (cofibrationGenerators.{v}) :=
  MorphismProperty.hasSmallObjectArgument_of_isPresentable _ (fun {A B} i hi => by
    change MorphismProperty.ofHoms CofibrationGenerator.map i at hi
    rcases hi with ⟨j⟩
    exact isPresentable_of_isCardinalPresentable _ Cardinal.aleph0)

/-- The fibration generators admit the small object argument. -/
instance hasSmallObjectArgument_fibrationGenerators :
    MorphismProperty.HasSmallObjectArgument.{v} (fibrationGenerators.{v}) :=
  MorphismProperty.hasSmallObjectArgument_of_isPresentable _ (fun {A B} i hi => by
    change MorphismProperty.ofHoms (fun _ : Unit => pointToWalkingIso) i at hi
    rcases hi with ⟨u⟩
    cases u
    exact isPresentable_of_isCardinalPresentable _ Cardinal.aleph0)

/-- A functor is surjective and fully faithful exactly when it is an isofibration and an
equivalence of categories. -/
theorem isIsofibration_and_isEquivalence_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    p.toFunctor.IsIsofibration ∧ p.toFunctor.IsEquivalence ↔
      Function.Surjective p.toFunctor.obj ∧ p.toFunctor.Full ∧ p.toFunctor.Faithful := by
  constructor
  · rintro ⟨hp, he⟩
    let _ := hp
    let _ := he
    refine ⟨?_, inferInstance, inferInstance⟩
    intro d
    obtain ⟨c, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage p.toFunctor d
    obtain ⟨b, φ, hφ⟩ := Functor.IsIsofibration.exists_iso_lift_dom p.toFunctor rfl e
    let _ := hφ
    exact ⟨b, IsHomLift.codomain_eq p.toFunctor e.hom φ.hom⟩
  · rintro ⟨hs, hf, ht⟩
    let _ := hf
    let _ := ht
    let _ : p.toFunctor.EssSurj := ⟨fun d => by
      obtain ⟨c, rfl⟩ := hs d
      exact ⟨c, ⟨Iso.refl _⟩⟩⟩
    let _ : p.toFunctor.IsEquivalence := {}
    exact ⟨Functor.IsIsofibration.of_obj_surjective p.toFunctor hs, inferInstance⟩

/-- Right lifting against the first three generators characterizes surjective fully faithful
functors. -/
theorem rlp_cofibrationGenerators_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    cofibrationGenerators.rlp p ↔
      Function.Surjective p.toFunctor.obj ∧ p.toFunctor.Full ∧ p.toFunctor.Faithful := by
  constructor
  · intro hp
    exact ⟨(hasLiftingProperty_emptyToPoint_iff p).1 (hp _ emptyToPoint_mem_cofibrationGenerators),
      (hasLiftingProperty_twoPointToArrow_iff p).1 (hp _ twoPointToArrow_mem_cofibrationGenerators),
      (hasLiftingProperty_parallelPairToArrow_iff p).1
        (hp _ parallelPairToArrow_mem_cofibrationGenerators)⟩
  · rintro ⟨hs, hf, ht⟩
    intro A B i hi
    rcases hi with ⟨j⟩
    cases j with
    | empty => exact (hasLiftingProperty_emptyToPoint_iff p).2 hs
    | pair => exact (hasLiftingProperty_twoPointToArrow_iff p).2 hf
    | parallel => exact (hasLiftingProperty_parallelPairToArrow_iff p).2 ht

/-- Right lifting against the first three generators characterizes trivial fibrations. -/
theorem rlp_cofibrationGenerators_iff_isIsofibration_and_isEquivalence
    {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    cofibrationGenerators.rlp p ↔ p.toFunctor.IsIsofibration ∧ p.toFunctor.IsEquivalence :=
  (rlp_cofibrationGenerators_iff p).trans
    (isIsofibration_and_isEquivalence_iff p).symm

/-- Right lifting against the walking-isomorphism generator characterizes isofibrations. -/
theorem rlp_fibrationGenerators_iff {X Y : Cat.{v, v}} (p : X ⟶ Y) :
    fibrationGenerators.rlp p ↔ p.toFunctor.IsIsofibration := by
  constructor
  · intro hp
    exact (hasLiftingProperty_pointToWalkingIso_iff p).1
      (hp _ pointToWalkingIso_mem_fibrationGenerators)
  · intro hp A B i hi
    rcases hi with ⟨u⟩
    cases u
    exact (hasLiftingProperty_pointToWalkingIso_iff p).2 hp

end CategoryTheory.Cat.Generating
