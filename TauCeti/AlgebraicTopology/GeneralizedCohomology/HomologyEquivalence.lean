/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Equivalence
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.HomologyTheory
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.HomologyTheory

/-!
# Reduced and unreduced homology theories are equivalent

The homological form of `TauCeti.reducedEquivUnreduced`. The constructions and their properties are
those for cohomology theories with values in the opposite category, through
`TauCeti.ReducedHomologyTheory.op` and `TauCeti.UnreducedHomologyTheory.op`.

* A reduced homology theory `R` gives the unreduced theory `Eₙ(X, A) = Rₙ(X/A)`, with `X/∅ = X₊`
  (`TauCeti.ReducedHomologyTheory.toUnreduced`). Its connecting map is
  `Rₙ₊₁(X/A) ⟶ Rₙ₊₁(Σ(A₊)) ≅ Rₙ(A₊)`, the map induced by `TauCeti.CWPair.boundary` followed by the
  inverse suspension isomorphism, with no sign
  (`TauCeti.ReducedHomologyTheory.toUnreduced_δ_app`).
* An unreduced homology theory `E` gives the reduced theory `Rₙ(X) = Eₙ(X, *)`
  (`TauCeti.UnreducedHomologyTheory.toReduced`). Its inverse suspension isomorphism is
  `Eₙ₊₁(ΣX, *) ≅ Eₙ₊₁(CX, X) ⟶ Eₙ(X) ⟶ Eₙ(X, *)`, where the first map is inverse to the one induced
  by the collapse `TauCeti.CWPair.coneCollapse`
  (`TauCeti.UnreducedHomologyTheory.map_coneCollapse_comp_toReduced_suspensionIso_inv`).

The two constructions are inverse equivalences of categories for theories with values in an abelian
category (`TauCeti.unreducedHomologyEquivReduced`). The unit `Eₙ(X, A) ⟶ Eₙ(X/A, *)` and the counit
`Rₙ(X/*) ⟶ Rₙ(X)` are induced by the unit and the counit of the adjunction between `(X, A) ↦ X/A`
and `X ↦ (X, *)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.3 (reduced and
  unreduced homology theories).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace TauCeti

open CWPair

namespace ReducedHomologyTheory

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (E : ReducedHomologyTheory.{u} C) (n : ℤ)

/-- **The unreduced homology theory of a reduced homology theory** `R`: `Eₙ(X, A) = Rₙ(X/A)`, with
`X/∅ = X₊`. -/
@[expose] def toUnreduced : UnreducedHomologyTheory.{u} C := E.op.toUnreduced.unop

@[simp]
lemma toUnreduced_E : E.toUnreduced.E n = homotopyQuotient ⋙ E.E n := (rfl)

/-- The connecting map `Rₙ₊₁(X/A) ⟶ Rₙ₊₁(Σ(A₊)) ≅ Rₙ(A₊)` of the unreduced theory. -/
lemma toUnreduced_δ_app (X : CWPair.{u}) :
    (E.toUnreduced.δ n).app X = (E.E (n + 1)).map (boundary.app X) ≫
      (E.suspensionIso n).inv.app (homotopyQuotient.obj (subspace.obj X)) := by
  refine Quiver.Hom.op_inj ((E.op.unreducedδ_app n (Opposite.op X)).trans ?_)
  exact congrArg (· ≫ _) (Category.comp_id _)

end

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- The passage from reduced to unreduced homology theories, as a functor. -/
@[expose, simps obj]
def toUnreducedFunctor : ReducedHomologyTheory.{u} C ⥤ UnreducedHomologyTheory.{u} C where
  obj E := E.toUnreduced
  map φ := ((UnreducedHomologyTheory.unopFunctor C).map
    ((ReducedCohomologyTheory.toUnreducedFunctor Cᵒᵖ).map ((opFunctor C).map φ.op))).unop
  map_id _ := UnreducedHomologyTheory.hom_ext fun _ ↦ rfl
  map_comp _ _ := UnreducedHomologyTheory.hom_ext fun _ ↦ rfl

@[simp]
lemma toUnreducedFunctor_map_hom_app {E F : ReducedHomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ)
    (X : CWPair.{u}) :
    (((toUnreducedFunctor C).map φ).hom n).app X = (φ.hom n).app (homotopyQuotient.obj X) :=
  (rfl)

end ReducedHomologyTheory

namespace UnreducedHomologyTheory

variable {C : Type*} [Category* C] [Abelian C] (E : UnreducedHomologyTheory.{u} C) (n : ℤ)

/-- **The reduced homology theory of an unreduced homology theory** `E`: `Rₙ(X) = Eₙ(X, *)`. -/
@[expose] def toReduced : ReducedHomologyTheory.{u} C := E.op.toReduced.unop

@[simp]
lemma toReduced_E_obj (X : PointedCWHomotopyCat.{u}) :
    (E.toReduced.E n).obj X = (E.E n).obj (pointed.obj X.underlying) :=
  (rfl)

/-- On the class of a based map `f` the reduced theory is `E` on `(X, *) ⟶ (Y, *)`. -/
lemma toReduced_E_map_quotient_map
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (E.toReduced.E n).map (PointedCWHomotopyCat.quotient.map f) = (E.E n).map (pointed.map f) :=
  Quiver.Hom.op_inj (E.op.reducedE_map_quotient_map n f)

/-- The collapse `(CX, X) ⟶ (ΣX, *)` induces an isomorphism. -/
instance isIso_map_coneCollapse (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    IsIso ((E.E n).map (coneCollapse.app X)) :=
  have := isIso_quotient_map_coneCollapse X
  (isIso_op_iff _).1 (E.op.isIso_map_of_isIso_quotient_map n (coneCollapse.app X))

/-- **The suspension isomorphism of the reduced theory**: on classes coming from `Eₙ₊₁(CX, X)`, its
inverse is `Eₙ₊₁(CX, X) ⟶ Eₙ(X) ⟶ Eₙ(X, *)`, with no sign. As `Eₙ₊₁(CX, X) ⟶ Eₙ₊₁(ΣX, *)` is an
isomorphism (`TauCeti.UnreducedHomologyTheory.isIso_map_coneCollapse`), this determines it. -/
@[reassoc]
theorem map_coneCollapse_comp_toReduced_suspensionIso_inv
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.E (n + 1)).map (coneCollapse.app X) ≫
        (E.toReduced.suspensionIso n).inv.app (PointedCWHomotopyCat.quotient.obj X) =
      (E.δ n).app (cone.obj X) ≫ (E.E n).map (ambientπ.app (pointed.obj X)) := by
  have h : ((E.toReduced.suspensionIso n).inv.app (PointedCWHomotopyCat.quotient.obj X)).op =
      (E.op.pointedSuspensionIso n).hom.app (.op X) :=
    (congrArg Quiver.Hom.op (E.op.toReduced.unop_suspensionIso_inv_app n
      (PointedCWHomotopyCat.quotient.obj X))).trans
        (E.op.reducedSuspensionIso_hom_app n (.op (PointedCWHomotopyCat.quotient.obj X)))
  refine Quiver.Hom.op_inj (.trans ?_
    ((E.op.pointedSuspensionIso_hom_app_comp_map_coneCollapse n X).trans
      (E.op.coneδ_app n (.op X))))
  exact congrArg (· ≫ ((E.E (n + 1)).map (coneCollapse.app X)).op) h

variable (C) in
/-- The passage from unreduced to reduced homology theories, as a functor. -/
@[expose, simps obj]
def toReducedFunctor : UnreducedHomologyTheory.{u} C ⥤ ReducedHomologyTheory.{u} C where
  obj E := E.toReduced
  map φ := ((ReducedHomologyTheory.unopFunctor C).map
    ((UnreducedCohomologyTheory.toReducedFunctor Cᵒᵖ).map ((opFunctor C).map φ.op))).unop
  map_id _ := ReducedHomologyTheory.hom_ext fun _ ↦ rfl
  map_comp _ _ := ReducedHomologyTheory.hom_ext fun _ ↦ rfl

@[simp]
lemma toReducedFunctor_map_hom_app {E F : UnreducedHomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ)
    (X : PointedCWHomotopyCat.{u}) :
    (((toReducedFunctor C).map φ).hom n).app X = (φ.hom n).app (pointed.obj X.underlying) :=
  (rfl)

end UnreducedHomologyTheory

/-! ### The equivalence -/

variable {C : Type*} [Category* C] [Abelian C]

/-- The unreduced theories of `E`, formed in `C` and in `Cᵒᵖ`, have the same suspension
isomorphisms: `unopOpIso` is a morphism of theories and the identity in each degree. -/
private lemma suspensionIso_toReduced_op_toUnreduced (E : ReducedHomologyTheory.{u} C) (n : ℤ)
    (X : PointedCWHomotopyCat.{u}) :
    (E.toUnreduced.op.toReduced.suspensionIso n).hom.app (.op X) =
      (E.op.toUnreduced.toReduced.suspensionIso n).hom.app (.op X) := by
  have key (m) (Y : CWPair.{u}ᵒᵖ) : (E.op.toUnreduced.unopOpIso.hom.hom m).app Y = 𝟙 _ :=
    congr($(E.op.toUnreduced.unopOpIso_hom_hom m).app Y)
  have h := ((UnreducedCohomologyTheory.toReducedFunctor Cᵒᵖ).map
    E.op.toUnreduced.unopOpIso.hom).comm_app n (.op X)
  exact (Category.comp_id _).symm.trans <| (congrArg (_ ≫ ·) (key (n + 1) _)).symm.trans <|
    h.trans <| (congrArg (· ≫ _) (key n _)).trans (Category.id_comp _)

/-- The comparison `Rₙ(X/*) ⟶ Rₙ(X)` between the reduced theory of the unreduced theory of `R` and
`R`, a morphism of reduced theories. -/
def ReducedHomologyTheory.comparison (E : ReducedHomologyTheory.{u} C) :
    E.toUnreduced.toReduced ⟶ E where
  hom n :=
    { app X := (E.E n).map
        (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.underlying))
      naturality _ _ f := Quiver.Hom.op_inj <| by
        have h := ((E.op.comparison.hom n).naturality f.op).symm
        rw [E.op.comparison_hom_app, E.op.comparison_hom_app] at h
        exact h }
  comm n := NatTrans.ext <| funext fun X ↦ by
    have h := (E.op.comparison.comm_app n (.op X))
    rw [E.op.comparison_hom_app, E.op.comparison_hom_app, op_suspensionIso_hom_app] at h
    have h' : (E.E (n + 1)).map (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app
        (PointedCWHomotopyCat.reducedSuspension.obj X).underlying)) ≫
          (E.suspensionIso n).inv.app X =
        (E.toUnreduced.toReduced.suspensionIso n).inv.app X ≫ (E.E n).map
          (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.underlying)) :=
      (congrArg Quiver.Hom.unop h).trans <| congrArg (· ≫ _) <|
        (congrArg Quiver.Hom.unop (suspensionIso_toReduced_op_toUnreduced E n X)).symm.trans
          (E.toUnreduced.op.toReduced.unop_suspensionIso_inv_app n X).symm
    exact (CommSq.horiz_inv (f := ((E.toUnreduced.toReduced.suspensionIso n).app X).symm)
      (i := ((E.suspensionIso n).app X).symm) ⟨h'.symm⟩).w

/-- The comparison `Eₙ(X, A) ⟶ Eₙ(X/A, *)` between `E` and the unreduced theory of the reduced
theory of `E`, a morphism of unreduced theories. -/
def UnreducedHomologyTheory.comparison (E : UnreducedHomologyTheory.{u} C) :
    E ⟶ E.toReduced.toUnreduced where
  hom n :=
    { app X := (E.E n).map (quotientAdjunction.unit.app X)
      naturality _ _ f := Quiver.Hom.op_inj <| by
        have h := ((E.op.comparison.hom n).naturality f.op).symm
        rw [E.op.comparison_hom_app, E.op.comparison_hom_app] at h
        exact h }
  comm n := NatTrans.ext <| funext fun X ↦ by
    have h := (E.op.comparison.comm_app n (.op X))
    rw [E.op.comparison_hom_app, E.op.comparison_hom_app] at h
    refine (congrArg Quiver.Hom.unop h).symm.trans (congrArg (_ ≫ ·) ?_)
    refine (congrArg Quiver.Hom.unop (E.op.toReduced.unreducedδ_app n (.op X))).trans ?_
    refine .trans ?_ (E.toReduced.toUnreduced_δ_app n X).symm
    exact congrArg (_ ≫ ·) (E.op.toReduced.unop_suspensionIso_inv_app n _).symm

lemma ReducedHomologyTheory.comparison_hom_app (E : ReducedHomologyTheory.{u} C) (n : ℤ)
    (X : PointedCWHomotopyCat.{u}) : (E.comparison.hom n).app X = (E.E n).map
      (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.underlying)) :=
  (rfl)

lemma UnreducedHomologyTheory.comparison_hom_app (E : UnreducedHomologyTheory.{u} C) (n : ℤ)
    (X : CWPair.{u}) :
    (E.comparison.hom n).app X = (E.E n).map (quotientAdjunction.unit.app X) :=
  (rfl)

instance ReducedHomologyTheory.isIso_comparison (E : ReducedHomologyTheory.{u} C) :
    IsIso E.comparison :=
  (isIso_iff_isIso_app _).2 fun n X ↦
    inferInstanceAs (IsIso ((PointedCWHomotopyCat.quotient ⋙ E.E n).map
      (quotientAdjunction.counit.app X.underlying)))

instance UnreducedHomologyTheory.isIso_comparison (E : UnreducedHomologyTheory.{u} C) :
    IsIso E.comparison :=
  (isIso_iff_isIso_app _).2 fun n X ↦
    (E.comparison_hom_app n X).symm ▸ E.isIso_map_quotientAdjunction_unit_app n X

/-- The triangle identity: it is that of the adjunction between `(X, A) ↦ X/A` and `X ↦ (X, *)`. -/
private lemma toReducedFunctor_map_comparison_comp_comparison (E : UnreducedHomologyTheory.{u} C) :
    (UnreducedHomologyTheory.toReducedFunctor C).map E.comparison ≫ E.toReduced.comparison =
      𝟙 E.toReduced := by
  refine ReducedHomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ ?_)
  refine (congrArg₂ (· ≫ ·) (E.comparison_hom_app n (pointed.obj X.underlying))
    ((E.toReduced.comparison_hom_app n X).trans (E.toReduced_E_map_quotient_map n _))).trans ?_
  exact ((E.E n).map_comp _ _).symm.trans <| (congrArg (E.E n).map
    (quotientAdjunction.right_triangle_components X.underlying)).trans ((E.E n).map_id _)

variable (C) in
/-- **Reduced and unreduced homology theories are equivalent.** The functors
`E ↦ (X ↦ Eₙ(X, *))` and `R ↦ ((X, A) ↦ Rₙ(X/A))` are inverse equivalences between the unreduced
homology theories on CW pairs and the reduced homology theories on pointed CW complexes, with values
in an abelian category. The body is exposed: the types of the statements on the unit and the counit
use the two functors. -/
@[expose] def unreducedHomologyEquivReduced :
    UnreducedHomologyTheory.{u} C ≌ ReducedHomologyTheory.{u} C where
  functor := UnreducedHomologyTheory.toReducedFunctor C
  inverse := ReducedHomologyTheory.toUnreducedFunctor C
  unitIso := NatIso.ofComponents (fun E ↦ (asIso E.comparison :)) fun φ ↦
    UnreducedHomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ by
      exact ((φ.hom n).naturality (quotientAdjunction.unit.app X)).symm)
  counitIso := NatIso.ofComponents (fun E ↦ (asIso E.comparison :)) fun φ ↦
    ReducedHomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ by
      exact ((φ.hom n).naturality
        (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.underlying))).symm)
  functor_unitIso_comp E := by exact toReducedFunctor_map_comparison_comp_comparison E

@[simp]
lemma unreducedHomologyEquivReduced_functor :
    (unreducedHomologyEquivReduced.{u} C).functor = UnreducedHomologyTheory.toReducedFunctor C :=
  (rfl)

@[simp]
lemma unreducedHomologyEquivReduced_inverse :
    (unreducedHomologyEquivReduced.{u} C).inverse = ReducedHomologyTheory.toUnreducedFunctor C :=
  (rfl)

/-- The unit of the equivalence is the comparison `Eₙ(X, A) ⟶ Eₙ(X/A, *)`. -/
@[simp]
lemma unreducedHomologyEquivReduced_unitIso_hom_app (E : UnreducedHomologyTheory.{u} C) :
    (unreducedHomologyEquivReduced C).unitIso.hom.app E = E.comparison :=
  (rfl)

/-- The counit of the equivalence is the comparison `Rₙ(X/*) ⟶ Rₙ(X)`. -/
@[simp]
lemma unreducedHomologyEquivReduced_counitIso_hom_app (E : ReducedHomologyTheory.{u} C) :
    (unreducedHomologyEquivReduced C).counitIso.hom.app E = E.comparison :=
  (rfl)

end TauCeti
