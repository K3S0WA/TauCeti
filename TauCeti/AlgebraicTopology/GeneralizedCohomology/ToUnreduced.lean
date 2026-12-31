/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.PairSequence
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Boundary
import TauCeti.Algebra.Homology.ExactSequence

/-!
# The unreduced cohomology theory of a reduced cohomology theory

A reduced cohomology theory `R` on pointed CW complexes gives the unreduced theory
`Eⁿ(X, A) = Rⁿ(X/A)` on CW pairs, where `X/∅ = X₊`
(`TauCeti.ReducedCohomologyTheory.toUnreduced`). Its connecting map is the suspension isomorphism
`Rⁿ(A₊) ≅ Rⁿ⁺¹(Σ(A₊))` followed by the pullback along the boundary map `X/A ⟶ Σ(A₊)`
(`TauCeti.CWPair.boundary`), without a sign. The construction is a functor
(`TauCeti.ReducedCohomologyTheory.toUnreducedFunctor`).

Exactness is the long exact sequence of a based CW pair isomorphic to `(X₊, A₊)`. Excision holds
because `A/(A ∩ B) ⟶ X/B` is a homeomorphism for subcomplexes with `A ∪ B = X`. Additivity follows
from the wedge axiom: the functor `(X, A) ↦ X/A` is a left adjoint, so it sends the disjoint union
of CW pairs to a coproduct, and in the pointed homotopy category the coproduct is the wedge sum.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.3 and Section 3.1
  (reduced and unreduced theories).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

namespace CWPair

/-- For subcomplexes `A` and `B` of a CW complex `X = A ∪ B` the inclusion induces an isomorphism
`A/(A ∩ B) ≅ X/B`. -/
lemma isIso_quotient_map_excision (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]
    (A B : CWComplex.Subcomplex (univ : Set X)) (h : (A : Set X) ∪ B = univ) :
    IsIso (quotient.map (excision A B)) := by
  have hB : range (ofSubcomplex X B).obj.map = (B : Set X) := TopPair.range_ofSubset_map
  have hi : ⇑(TopPair.Hom.fst (excision A B).hom) = fun x : (A : Set X) ↦ (x : X) :=
    funext (excision_hom_fst_apply A B)
  refine isIso_quotient_map_of_isHomeomorph _ (TopPair.isHomeomorph_ordinaryPairQuotientMap _
    (hi ▸ A.closed.isClosedEmbedding_subtypeVal) (hB ▸ B.closed) (fun x hx ↦ ?_) ?_)
  · exact ⟨⟨x.val, x.property, hB.subset ((excision_hom_fst_apply A B x) ▸ hx)⟩, rfl⟩
  · exact (congrArg₂ (· ∪ ·) ((congrArg range hi).trans Subtype.range_coe) hB).trans h

/-- The quotient of a disjoint union of CW pairs is the coproduct of the quotients in the pointed
homotopy category. -/
def homotopyQuotientSigmaIsColimit {ι : Type u} (X : ι → CWPair.{u}) :
    IsColimit (Cofan.mk (homotopyQuotient.obj (sigma X))
      fun i ↦ homotopyQuotient.map (sigmaι X i)) :=
  have := TopPair.pointedQuotientAdjunction.{u}.leftAdjoint_preservesColimits
  isColimitOfReflects (ObjectProperty.ι _) <| (isColimitMapCoconeCofanMkEquiv _ _ _).symm <|
    isColimitMapCoconeCofanMkEquiv (TopPair.pointedQuotient ⋙ PointedHomotopyCat.quotient) _ _
      (isColimitOfPreserves _ (TopPair.sigmaCofanIsColimit fun i ↦ (X i).obj))

end CWPair

namespace ReducedCohomologyTheory

open CWPair

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (E : ReducedCohomologyTheory.{u} C)

/-- A reduced cohomology theory sends every coproduct of pointed CW complexes, indexed by a type of
their universe, to a product: the coproduct is isomorphic to the wedge sum. -/
def isLimitOfIsColimit (n : ℤ) {ι : Type u} {X : ι → PointedCWHomotopyCat.{u}}
    {W : PointedCWHomotopyCat.{u}} {f : ∀ i, X i ⟶ W} (h : IsColimit (Cofan.mk W f)) :
    IsLimit (Fan.mk ((E.E n).obj (op W)) fun i ↦ (E.E n).map (f i).op) :=
  let κ := (PointedCWHomotopyCat.wedgeIsColimit X).coconePointUniqueUpToIso h
  IsLimit.ofIsoLimit (E.wedgeIsLimit n X) <| Iso.symm <| Fan.ext ((E.E n).mapIso κ.op) fun i ↦
    (congrArg (fun g ↦ (E.E n).map (Quiver.Hom.op g))
      ((PointedCWHomotopyCat.wedgeIsColimit X).comp_coconePointUniqueUpToIso_hom h ⟨i⟩)).symm.trans
      ((E.E n).map_comp κ.hom.op _)

/-- The connecting map `Rⁿ(A₊) ⟶ Rⁿ⁺¹(X/A)` of the unreduced theory of a reduced theory `R`: the
suspension isomorphism followed by the pullback along the boundary map `X/A ⟶ Σ(A₊)`. -/
def unreducedδ (n : ℤ) :
    subspace.op ⋙ homotopyQuotient.op ⋙ E.E n ⟶ homotopyQuotient.op ⋙ E.E (n + 1) :=
  (subspace ⋙ homotopyQuotient).op.whiskerLeft (E.suspensionIso n).hom ≫
    Functor.whiskerRight (NatTrans.op boundary) (E.E (n + 1))

@[simp]
lemma unreducedδ_app (n : ℤ) (X : CWPair.{u}ᵒᵖ) :
    (E.unreducedδ n).app X =
      (E.suspensionIso n).hom.app (op (homotopyQuotient.obj (subspace.obj X.unop))) ≫
        (E.E (n + 1)).map (boundary.app X.unop).op :=
  (rfl)

private lemma map_square {C D : Type*} [Category* C] [Category* D] (F : Cᵒᵖ ⥤ D) {A B A' B' : C}
    {f : A ⟶ B} {g : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} (h : f ≫ b = a ≫ g) :
    F.map g.op ≫ F.map a.op = F.map b.op ≫ F.map f.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]

/-- The three exactness statements for `Eⁿ(X, A) = Rⁿ(X/A)`: they are those of the based CW pair
`(Y, B)` of `TauCeti.CWPair.exists_iso_pairConnecting`. -/
private theorem exact_unreduced (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((homotopyQuotient.op ⋙ E.E n).map (ambientπ.app X).op)
        ((homotopyQuotient.op ⋙ E.E n).map (subspaceι.app X).op)).Exact ∧
      (ComposableArrows.mk₂ ((homotopyQuotient.op ⋙ E.E n).map (subspaceι.app X).op)
        ((E.unreducedδ n).app (op X))).Exact ∧
      (ComposableArrows.mk₂ ((E.unreducedδ n).app (op X))
        ((homotopyQuotient.op ⋙ E.E (n + 1)).map (ambientπ.app X).op)).Exact := by
  obtain ⟨Y, _, _, _, B, hB, α, β, γ, h₁, h₂, h₃⟩ := X.exists_iso_pairConnecting
  have h := E.exact_pairSequence Y B hB n
  have hδ : (E.unreducedδ n).app (op X) ≫ (E.E (n + 1)).map γ.hom.op =
      (E.E n).map β.hom.op ≫ E.pairδ Y B hB n := by
    rw [unreducedδ_app, Category.assoc, map_square _ h₃, pairδ_def]
    exact ((E.suspensionIso n).hom.naturality_assoc β.hom.op _).symm
  exact ⟨ComposableArrows.exact_mk₂_of_iso (h.exact 0).exact_toComposableArrows
      ((E.E n).mapIso γ.op) ((E.E n).mapIso α.op) ((E.E n).mapIso β.op)
      (map_square (E.E n) h₂) (map_square (E.E n) h₁),
    ComposableArrows.exact_mk₂_of_iso (h.exact 1).exact_toComposableArrows
      ((E.E n).mapIso α.op) ((E.E n).mapIso β.op) ((E.E (n + 1)).mapIso γ.op)
      (map_square (E.E n) h₁) hδ,
    ComposableArrows.exact_mk₂_of_iso (h.exact 2).exact_toComposableArrows
      ((E.E n).mapIso β.op) ((E.E (n + 1)).mapIso γ.op) ((E.E (n + 1)).mapIso α.op)
      hδ (map_square (E.E (n + 1)) h₂)⟩

/-- **The unreduced cohomology theory of a reduced cohomology theory** `R`: `Eⁿ(X, A) = Rⁿ(X/A)`,
with `X/∅ = X₊`. -/
@[expose, simps E δ]
def toUnreduced : UnreducedCohomologyTheory.{u} C where
  E n := homotopyQuotient.op ⋙ E.E n
  δ n := E.unreducedδ n
  map_eq_of_homotopic n _ _ _ _ h :=
    congrArg (fun k ↦ (E.E n).map (Quiver.Hom.op k)) (homotopyQuotient_map_eq_of_homotopic h)
  exact_ambient n X := by exact (E.exact_unreduced n X).1
  exact_subspace n X := by exact (E.exact_unreduced n X).2.1
  exact_pair n X := by exact (E.exact_unreduced n X).2.2
  isIso_map_excision n X _ _ A B h :=
    have := isIso_quotient_map_excision X A B h
    inferInstanceAs (IsIso ((PointedCWHomotopyCat.quotient.op ⋙ E.E n).map
      (quotient.map (excision A B)).op))
  sigmaIsLimit n _ X := E.isLimitOfIsColimit n (homotopyQuotientSigmaIsColimit X)

/-- A morphism of reduced theories commutes with the connecting maps of the unreduced theories. -/
theorem unreducedδ_comm {E F : ReducedCohomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ) :
    E.unreducedδ n ≫ homotopyQuotient.op.whiskerLeft (φ.hom (n + 1)) =
      subspace.op.whiskerLeft (homotopyQuotient.op.whiskerLeft (φ.hom n)) ≫ F.unreducedδ n := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  simp only [NatTrans.comp_app, unreducedδ_app, Functor.whiskerLeft_app, Category.assoc]
  exact (congrArg _ ((φ.hom (n + 1)).naturality (boundary.app X.unop).op)).trans
    (φ.comm_app_assoc n (op (homotopyQuotient.obj (subspace.obj X.unop))) _)

variable (C) in
/-- The passage from reduced to unreduced cohomology theories, as a functor. -/
@[expose, simps obj]
def toUnreducedFunctor : ReducedCohomologyTheory.{u} C ⥤ UnreducedCohomologyTheory.{u} C where
  obj E := E.toUnreduced
  map φ :=
    { hom n := homotopyQuotient.op.whiskerLeft (φ.hom n)
      comm n := unreducedδ_comm φ n }
  map_id _ := UnreducedCohomologyTheory.hom_ext fun _ ↦ rfl
  map_comp _ _ := UnreducedCohomologyTheory.hom_ext fun _ ↦ rfl

@[simp]
lemma toUnreducedFunctor_map_hom_app {E F : ReducedCohomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ)
    (X : CWPair.{u}ᵒᵖ) : (((toUnreducedFunctor C).map φ).hom n).app X =
      (φ.hom n).app (op (homotopyQuotient.obj X.unop)) :=
  (rfl)

end ReducedCohomologyTheory

end TauCeti
