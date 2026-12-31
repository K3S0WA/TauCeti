/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.ToReduced

/-!
# Reduced and unreduced cohomology theories are equivalent

A reduced cohomology theory `R` on pointed CW complexes gives the unreduced theory
`Eⁿ(X, A) = Rⁿ(X/A)` on CW pairs (`TauCeti.ReducedCohomologyTheory.toUnreduced`), and an unreduced
theory `E` gives the reduced theory `Rⁿ(X) = Eⁿ(X, *)`
(`TauCeti.UnreducedCohomologyTheory.toReduced`). For theories with values in an abelian category
the two functors are inverse equivalences (`TauCeti.reducedEquivUnreduced`).

The unit `Rⁿ(X) ⟶ Rⁿ(X/*)` and the counit `Eⁿ(X/A, *) ⟶ Eⁿ(X, A)` are the pullbacks along the counit
and the unit of the adjunction between `(X, A) ↦ X/A` and `X ↦ (X, *)`. They are isomorphisms in
every degree, and the content is that they commute with the suspension isomorphisms and with the
connecting maps, with no sign:

* For the unit this is `TauCeti.CWPair.boundary_cone`: the boundary map `CX/X ⟶ Σ(X₊)` of the cone
  pair followed by `Σ(X₊) ⟶ ΣX` is the class of the collapse which defines the suspension
  isomorphism of `R`.
* For the counit the same statement settles the pair `(CW, W)` of a pointed CW complex `W`. Every CW
  pair `(X, A)` maps to such a pair with `W = A₊`, by a map which on `A` is the inclusion `A ⟶ A₊`
  (`TauCeti.CWPair.exists_map_cone`). Naturality then reduces the general case to the cone pair.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.3 and Section 3.1
  (reduced and unreduced theories).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

open CWPair

private lemma map_op_comp {C D : Type*} [Category* C] [Category* D] (F : Dᵒᵖ ⥤ C) {X Y Z : D}
    (f : X ⟶ Y) (g : Y ⟶ Z) : F.map g.op ≫ F.map f.op = F.map (f ≫ g).op :=
  (F.map_comp g.op f.op).symm

variable {C : Type*} [Category* C] [Abelian C]

namespace ReducedCohomologyTheory

variable (E : ReducedCohomologyTheory.{u} C) (n : ℤ)

/-- The comparison `Rⁿ(X) ⟶ Rⁿ(X/*)`. -/
private abbrev comparisonApp (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.E n).obj (op (PointedCWHomotopyCat.quotient.obj X)) ⟶
      (E.toUnreduced.E n).obj (op (pointed.obj X)) :=
  (E.E n).map (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X)).op

private lemma comparisonApp_naturality {X Y : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) :
    (E.E n).map f.op ≫ E.comparisonApp n X.underlying =
      E.comparisonApp n Y.underlying ≫ (E.toUnreduced.reducedE n).map f.op := by
  obtain ⟨g, rfl⟩ := PointedCWHomotopyCat.quotient.map_surjective (X := X.underlying)
    (Y := Y.underlying) f
  refine .trans ?_ (congrArg (_ ≫ ·) (E.toUnreduced.reducedE_map_quotient_map n g).symm)
  refine (map_op_comp (E.E n) _ _).trans (.trans ?_ (map_op_comp (E.E n) _ _).symm)
  refine congrArg (fun k ↦ (E.E n).map (Quiver.Hom.op k)) ?_
  exact (PointedCWHomotopyCat.quotient.map_comp _ _).symm.trans <|
    (congrArg _ (quotientAdjunction.counit.naturality g).symm).trans
      (PointedCWHomotopyCat.quotient.map_comp _ _)

/-- The comparison commutes with the suspension isomorphisms, with no sign. -/
private lemma comparisonApp_comm (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.suspensionIso n).hom.app (op (PointedCWHomotopyCat.quotient.obj X)) ≫
        E.comparisonApp (n + 1) (BasedTopologicalSpace.isPointedCW.reducedSuspension.obj X) =
      E.comparisonApp n X ≫ (E.toUnreduced.pointedSuspensionIso n).hom.app (op X) := by
  have := isIso_quotient_map_coneCollapse X
  have := E.toUnreduced.isIso_map_of_isIso_quotient_map (n + 1) (coneCollapse.app X)
  have h₁ : E.comparisonApp (n + 1) (BasedTopologicalSpace.isPointedCW.reducedSuspension.obj X) ≫
      (E.toUnreduced.E (n + 1)).map (coneCollapse.app X).op =
        (E.E (n + 1)).map (PointedCWHomotopyCat.quotient.map (coneQuotientCollapse X)).op :=
    (map_op_comp (E.E (n + 1)) _ _).trans <| congrArg (fun k ↦ (E.E (n + 1)).map (Quiver.Hom.op k))
      ((PointedCWHomotopyCat.quotient.map_comp _ _).symm.trans
        (congrArg _ (quotientAdjunction.homEquiv_counit _ _ _).symm))
  have h₂ : E.comparisonApp n X ≫ (E.toUnreduced.E n).map (ambientπ.app (pointed.obj X)).op =
      (E.E n).map (PointedCWHomotopyCat.quotient.map (forgetBasepoint X)).op :=
    (map_op_comp (E.E n) _ _).trans <| congrArg (fun k ↦ (E.E n).map (Quiver.Hom.op k))
      ((PointedCWHomotopyCat.quotient.map_comp _ _).symm.trans
        (congrArg _ (quotientAdjunction.homEquiv_counit _ _ _).symm))
  have h₃ := (E.suspensionIso n).hom.naturality
    (PointedCWHomotopyCat.quotient.map (forgetBasepoint X)).op
  refine (cancel_mono ((E.toUnreduced.E (n + 1)).map (coneCollapse.app X).op)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine .trans ?_ (Category.assoc _ _ _).symm
  refine .trans ?_ (congrArg (_ ≫ ·)
    (E.toUnreduced.pointedSuspensionIso_hom_app_comp_map_coneCollapse n X).symm)
  refine .trans ?_ (congrArg (_ ≫ ·) (E.toUnreduced.coneδ_app n (op X)).symm)
  refine .trans ?_ (Category.assoc _ _ _)
  refine .trans ?_ (congrArg₂ (· ≫ ·) h₂.symm (E.unreducedδ_app n (op (cone.obj X))).symm)
  refine .trans ?_ (Category.assoc _ _ _)
  refine .trans ?_ (congrArg (· ≫ _) h₃.symm)
  refine .trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (.trans (congrArg (fun k ↦ (E.E (n + 1)).map (Quiver.Hom.op k))
    (boundary_cone X).symm) (map_op_comp (E.E (n + 1)) _ _).symm)

end ReducedCohomologyTheory

namespace UnreducedCohomologyTheory

variable (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- The comparison commutes with the connecting map of `(CW, W)`, on classes from `Eⁿ(W, *)`. -/
private lemma homotopyQuotientIso_comm_cone
    (W : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.reducedE n).map (PointedCWHomotopyCat.quotient.map (forgetBasepoint W)).op ≫
        (E.toReduced.unreducedδ n).app (op (cone.obj W)) ≫
          (E.homotopyQuotientIso (n + 1)).hom.app (op (cone.obj W)) =
      (E.reducedE n).map (PointedCWHomotopyCat.quotient.map (forgetBasepoint W)).op ≫
        (E.homotopyQuotientIso n).hom.app (op (subspace.obj (cone.obj W))) ≫
          (E.δ n).app (op (cone.obj W)) := by
  have key (m) {P : CWPair.{u}} {Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
      (g : P ⟶ pointed.obj Y) : (E.reducedE m).map (PointedCWHomotopyCat.quotient.map
        ((quotientAdjunction.homEquiv P Y).symm g)).op ≫ (E.homotopyQuotientIso m).hom.app (op P) =
          (E.E m).map g.op :=
    (congrArg₂ (· ≫ ·) (E.reducedE_map_quotient_map m _)
      (E.homotopyQuotientIso_hom_app m _)).trans <| (map_op_comp (E.E m) _ _).trans <|
        congrArg (fun k ↦ (E.E m).map (Quiver.Hom.op k)) <|
          (quotientAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h₁ : (E.reducedE (n + 1)).map (PointedCWHomotopyCat.reducedSuspension.map
      (PointedCWHomotopyCat.quotient.map (forgetBasepoint W))).op ≫
        (E.reducedE (n + 1)).map (boundary.app (cone.obj W)).op ≫
          (E.homotopyQuotientIso (n + 1)).hom.app (op (cone.obj W)) =
      (E.E (n + 1)).map (coneCollapse.app W).op :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) ((map_op_comp (E.reducedE (n + 1)) _
      _).trans (congrArg (fun k ↦ (E.reducedE (n + 1)).map (Quiver.Hom.op k))
        (boundary_cone W)))).trans (key (n + 1) (coneCollapse.app W))
  have h₃ := (E.reducedSuspensionIso n).hom.naturality
    (PointedCWHomotopyCat.quotient.map (forgetBasepoint W)).op
  refine .trans ?_ ((congrArg (· ≫ (E.δ n).app (op (cone.obj W)))
    (key n (ambientπ.app (pointed.obj W)))).symm.trans (Category.assoc _ _ _))
  refine .trans ?_ (E.coneδ_app n (op W))
  refine .trans ?_ (E.pointedSuspensionIso_hom_app_comp_map_coneCollapse n W)
  refine .trans ?_ (congrArg (_ ≫ ·) h₁)
  refine (congrArg (_ ≫ · ≫ _) (E.toReduced.unreducedδ_app n (op (cone.obj W)))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (· ≫ _) ?_)
  exact E.reducedSuspensionIso_hom_app n (op (PointedCWHomotopyCat.quotient.obj W))

omit [Abelian C] in
/-- A square `d ≫ q = p ≫ d'` commutes if it receives a map from another square, given by `t`, `g`,
`t'` and `g'`, such that `t` has a section `s` and the other square commutes after `s`. -/
private lemma comm_of_section {A A' B B' X X' Y Y' : C} {s : A ⟶ B} {t : B ⟶ A} {d : A ⟶ X}
    {d₀ : B ⟶ Y} {g : Y ⟶ X} {q : X ⟶ X'} {q₀ : Y ⟶ Y'} {g' : Y' ⟶ X'} {p : A ⟶ A'} {p₀ : B ⟶ B'}
    {t' : B' ⟶ A'} {d' : A' ⟶ X'} {d₀' : B' ⟶ Y'} (hs : s ≫ t = 𝟙 A) (h₁ : t ≫ d = d₀ ≫ g)
    (h₂ : g ≫ q = q₀ ≫ g') (h₃ : t ≫ p = p₀ ≫ t') (h₄ : t' ≫ d' = d₀' ≫ g')
    (h : s ≫ d₀ ≫ q₀ = s ≫ p₀ ≫ d₀') : d ≫ q = p ≫ d' := by
  rw [← Category.id_comp (d ≫ q), ← Category.id_comp (p ≫ d'), ← hs, Category.assoc,
    reassoc_of% h₁, h₂, reassoc_of% h, Category.assoc, reassoc_of% h₃, h₄]

/-- The comparison commutes with the connecting maps, with no sign. -/
private lemma homotopyQuotientIso_comm (X : CWPair.{u}) :
    (E.toReduced.unreducedδ n).app (op X) ≫ (E.homotopyQuotientIso (n + 1)).hom.app (op X) =
      (E.homotopyQuotientIso n).hom.app (op (subspace.obj X)) ≫ (E.δ n).app (op X) := by
  obtain ⟨f, hf⟩ := X.exists_map_cone
  let W := quotient.obj (subspace.obj X)
  have hp : quotient.map (subspace.map f) ≫ forgetBasepoint W = 𝟙 W :=
    (quotientAdjunction.homEquiv_naturality_left_symm _ _).symm.trans <|
      (congrArg (quotientAdjunction.homEquiv _ _).symm hf).trans <|
        (quotientAdjunction.homEquiv _ _).symm_apply_eq.2 (quotientAdjunction.homEquiv_id _).symm
  have hs : (E.reducedE n).map (PointedCWHomotopyCat.quotient.map (forgetBasepoint W)).op ≫
      (E.reducedE n).map (homotopyQuotient.map (subspace.map f)).op = 𝟙 _ :=
    (map_op_comp (E.reducedE n) _ _).trans <|
      (congrArg (fun k ↦ (E.reducedE n).map (Quiver.Hom.op k))
        ((PointedCWHomotopyCat.quotient.map_comp _ _).symm.trans
          ((congrArg PointedCWHomotopyCat.quotient.map hp).trans
            (PointedCWHomotopyCat.quotient.map_id _)))).trans ((E.reducedE n).map_id _)
  exact comm_of_section hs ((E.toReduced.unreducedδ n).naturality f.op)
    ((E.homotopyQuotientIso (n + 1)).hom.naturality f.op)
    ((E.homotopyQuotientIso n).hom.naturality (subspace.map f).op)
    ((E.δ n).naturality f.op) (E.homotopyQuotientIso_comm_cone n _)

end UnreducedCohomologyTheory

/-! ### The equivalence -/

/-- The comparison `Rⁿ(X) ⟶ Rⁿ(X/*)` between a reduced theory `R` and the reduced theory of its
unreduced theory, a morphism of reduced theories. -/
def ReducedCohomologyTheory.comparison (E : ReducedCohomologyTheory.{u} C) :
    E ⟶ E.toUnreduced.toReduced where
  hom n :=
    { app X := (E.E n).map
        (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.unop.underlying)).op
      naturality _ _ f := E.comparisonApp_naturality n f.unop }
  comm n := NatTrans.ext (funext fun X ↦ (E.comparisonApp_comm n X.unop.underlying).trans
    (congrArg (_ ≫ ·) (E.toUnreduced.reducedSuspensionIso_hom_app n X).symm))

lemma ReducedCohomologyTheory.comparison_hom_app (E : ReducedCohomologyTheory.{u} C) (n : ℤ)
    (X : PointedCWHomotopyCat.{u}ᵒᵖ) : (E.comparison.hom n).app X = (E.E n).map
      (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X.unop.underlying)).op :=
  (rfl)

/-- The comparison `Eⁿ(X/A, *) ⟶ Eⁿ(X, A)` between the unreduced theory of the reduced theory of
`E` and `E`, a morphism of unreduced theories. -/
def UnreducedCohomologyTheory.comparison (E : UnreducedCohomologyTheory.{u} C) :
    E.toReduced.toUnreduced ⟶ E where
  hom n := (E.homotopyQuotientIso n).hom
  comm n := NatTrans.ext (funext fun X ↦ E.homotopyQuotientIso_comm n X.unop)

lemma UnreducedCohomologyTheory.comparison_hom_app (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)
    (X : CWPair.{u}ᵒᵖ) : (E.comparison.hom n).app X =
      (E.E n).map (quotientAdjunction.unit.app X.unop).op :=
  E.homotopyQuotientIso_hom_app n X

instance ReducedCohomologyTheory.isIso_comparison (E : ReducedCohomologyTheory.{u} C) :
    IsIso E.comparison :=
  (isIso_iff_isIso_app _).2 fun n X ↦
    inferInstanceAs (IsIso ((PointedCWHomotopyCat.quotient.op ⋙ E.E n).map
      (quotientAdjunction.counit.app X.unop.underlying).op))

instance UnreducedCohomologyTheory.isIso_comparison (E : UnreducedCohomologyTheory.{u} C) :
    IsIso E.comparison :=
  (isIso_iff_isIso_app _).2 fun n X ↦
    inferInstanceAs (IsIso ((E.homotopyQuotientIso n).hom.app X))

/-- The triangle identity: it is that of the adjunction between `(X, A) ↦ X/A` and `X ↦ (X, *)`. -/
private lemma toUnreducedFunctor_map_comparison_comp_comparison
    (E : ReducedCohomologyTheory.{u} C) :
    (ReducedCohomologyTheory.toUnreducedFunctor C).map E.comparison ≫ E.toUnreduced.comparison =
      𝟙 E.toUnreduced := by
  refine UnreducedCohomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ ?_)
  refine (congrArg₂ (· ≫ ·) (E.comparison_hom_app n (op (homotopyQuotient.obj X.unop)))
    (E.toUnreduced.comparison_hom_app n X)).trans ((map_op_comp (E.E n) _ _).trans ?_)
  refine (congrArg (fun k ↦ (E.E n).map (Quiver.Hom.op k)) ?_).trans ((E.E n).map_id _)
  exact (PointedCWHomotopyCat.quotient.map_comp _ _).symm.trans
    ((congrArg _ (quotientAdjunction.left_triangle_components X.unop)).trans
      (PointedCWHomotopyCat.quotient.map_id _))

variable (C) in
/-- **Reduced and unreduced cohomology theories are equivalent.** The functors
`R ↦ ((X, A) ↦ Rⁿ(X/A))` and `E ↦ (X ↦ Eⁿ(X, *))` are inverse equivalences between the reduced
cohomology theories on pointed CW complexes and the unreduced cohomology theories on CW pairs, with
values in an abelian category. The body is exposed: the types of the statements on the unit and the
counit use the two functors. -/
@[expose] def reducedEquivUnreduced :
    ReducedCohomologyTheory.{u} C ≌ UnreducedCohomologyTheory.{u} C where
  functor := ReducedCohomologyTheory.toUnreducedFunctor C
  inverse := UnreducedCohomologyTheory.toReducedFunctor C
  unitIso := NatIso.ofComponents (fun E ↦ (asIso E.comparison :)) fun φ ↦
    ReducedCohomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ by
      exact ((φ.hom n).naturality _).symm)
  counitIso := NatIso.ofComponents (fun E ↦ (asIso E.comparison :)) fun φ ↦
    UnreducedCohomologyTheory.hom_ext fun n ↦ NatTrans.ext (funext fun X ↦ by
      refine (congrArg (_ ≫ ·) (UnreducedCohomologyTheory.comparison_hom_app _ n X)).trans
        (.trans ?_ (congrArg (· ≫ _) (UnreducedCohomologyTheory.comparison_hom_app _ n X).symm))
      exact ((φ.hom n).naturality _).symm)
  functor_unitIso_comp E := by exact toUnreducedFunctor_map_comparison_comp_comparison E

@[simp]
lemma reducedEquivUnreduced_functor :
    (reducedEquivUnreduced.{u} C).functor = ReducedCohomologyTheory.toUnreducedFunctor C :=
  (rfl)

@[simp]
lemma reducedEquivUnreduced_inverse :
    (reducedEquivUnreduced.{u} C).inverse = UnreducedCohomologyTheory.toReducedFunctor C :=
  (rfl)

/-- The unit of the equivalence is the comparison `Rⁿ(X) ⟶ Rⁿ(X/*)`. -/
@[simp]
lemma reducedEquivUnreduced_unitIso_hom_app (E : ReducedCohomologyTheory.{u} C) :
    (reducedEquivUnreduced C).unitIso.hom.app E = E.comparison :=
  (rfl)

/-- The counit of the equivalence is the comparison `Eⁿ(X/A, *) ⟶ Eⁿ(X, A)`. -/
@[simp]
lemma reducedEquivUnreduced_counitIso_hom_app (E : UnreducedCohomologyTheory.{u} C) :
    (reducedEquivUnreduced C).counitIso.hom.app E = E.comparison :=
  (rfl)

end TauCeti
