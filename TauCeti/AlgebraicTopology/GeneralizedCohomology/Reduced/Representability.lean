/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.BrownRepresentability
import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.MayerVietoris
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Reduced cohomology theories are representable on connected complexes

Let `E` be a reduced cohomology theory with values in abelian groups. In every degree `q` the
functor `X ↦ E^q(X)` on connected pointed CW complexes is representable, by Brown's theorem: there
are a connected pointed CW complex `K` and a class `u` in `E^q(K)` such that `f ↦ f^*(u)` is a
bijection `[X, K]_* → E^q(X)` (`TauCeti.ReducedCohomologyTheory.exists_universal`). For ordinary
cohomology with coefficients in `G` and `q ≥ 1`, the complex `K` is an Eilenberg–MacLane space
`K(G, q)`.

A morphism of theories `E ⟶ E'` gives in each degree a unique pointed homotopy class of maps of the
representing complexes compatible with the universal classes
(`TauCeti.ReducedCohomologyTheory.existsUnique_map_universal`).

The restriction to connected complexes cannot be dropped in this form: a connected complex receives
only one class of based maps from `S⁰`, while `E⁰(S⁰)` need not vanish.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, Theorems 4E.1
  and 4E.2, pp. 448–449.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti.ReducedCohomologyTheory

open ConnectedPointedCWHomotopyCat

variable (E : ReducedCohomologyTheory.{u} AddCommGrpCat.{u}) (q : ℤ)

/-- The set-valued functor `X ↦ E^q(X)` on connected pointed CW complexes. -/
abbrev connectedFunctor : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type u :=
  toPointedCW.op ⋙ E.E q ⋙ forget AddCommGrpCat

/-- A reduced cohomology theory takes wedge sums of connected complexes to products. -/
theorem bijective_connectedFunctor_wedge ⦃ι : Type u⦄
    (X : ι → ConnectedPointedCWHomotopyCat.{u}) :
    Function.Bijective fun (x : (E.connectedFunctor q).obj (op (wedge X))) i ↦
      (E.connectedFunctor q).map (wedgeι X i).op x :=
  Concrete.bijective_fan_projections (E.wedgeIsLimit q fun i ↦ toPointedCW.obj (X i))

/-- A reduced cohomology theory takes homotopy pushouts of connected complexes to weak
pullbacks. -/
theorem isHalfExact_connectedFunctor : (E.connectedFunctor q).IsHalfExact :=
  (isHalfExact_iff_forall_subcomplex _).2 fun X _ _ _ _ _ _ _ _ _ hA hB hAB a b h ↦
    E.exists_map_eq_of_sup_eq_top q X hA hB hAB a b h

/-- **Reduced cohomology theories are representable on connected pointed CW complexes.** In each
degree `q` there are a connected pointed CW complex `K` and a class `u` in `E^q(K)` such that
`f ↦ f^*(u)` is a bijection `[X, K]_* → E^q(X)` for every connected pointed CW complex `X`. -/
theorem exists_universal :
    ∃ (K : ConnectedPointedCWHomotopyCat.{u}) (u : (E.E q).obj (op (toPointedCW.obj K))),
      ∀ X : ConnectedPointedCWHomotopyCat.{u},
        Function.Bijective fun f : X ⟶ K ↦ (E.E q).map (toPointedCW.map f).op u :=
  ConnectedPointedCWHomotopyCat.exists_universal (E.connectedFunctor q)
    (E.bijective_connectedFunctor_wedge q) (E.isHalfExact_connectedFunctor q)

instance : (E.connectedFunctor q).IsRepresentable :=
  isRepresentable _ (E.bijective_connectedFunctor_wedge q) (E.isHalfExact_connectedFunctor q)

variable {E q}

/-- **Representing complexes are natural in the theory.** If `u'` is a universal class of `E'` in
degree `q`, then for a morphism of theories `η : E ⟶ E'` and a class `u` in `E^q(K)` there is a
unique pointed homotopy class `φ : K ⟶ K'` with `φ^*(u') = η(u)`. When `u` is universal, `φ`
represents `η`. -/
theorem existsUnique_map_universal {E' : ReducedCohomologyTheory.{u} AddCommGrpCat.{u}} (η : E ⟶ E')
    {K K' : ConnectedPointedCWHomotopyCat.{u}} (u : (E.E q).obj (op (toPointedCW.obj K)))
    {u' : (E'.E q).obj (op (toPointedCW.obj K'))}
    (hu' : ∀ X : ConnectedPointedCWHomotopyCat.{u},
      Function.Bijective fun f : X ⟶ K' ↦ (E'.E q).map (toPointedCW.map f).op u') :
    ∃! φ : K ⟶ K', (E'.E q).map (toPointedCW.map φ).op u' = (η.hom q).app _ u :=
  (hu' K).existsUnique _

end TauCeti.ReducedCohomologyTheory
