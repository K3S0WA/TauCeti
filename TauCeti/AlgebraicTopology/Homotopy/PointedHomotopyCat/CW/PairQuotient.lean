/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Pair
public import TauCeti.Topology.Category.BasedTopologicalSpace.PointedQuotient
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The pointed quotient of a CW pair

The quotient `X/A` of a CW pair, based at the collapsed point, is a pointed CW complex
(`TopPair.isPointedCW_pointedQuotient`). This gives the functor `TauCeti.CWPair.quotient` from CW
pairs to pointed CW complexes and based maps. It is left adjoint to the functor `X ↦ (X, *)`
(`TauCeti.CWPair.quotientAdjunction`), and the unit of the adjunction is the collapse map
`(X, A) ⟶ (X/A, *)`.

Homotopic maps of CW pairs `(X, A) ⟶ (Y, B)` induce the same morphism `X/A ⟶ Y/B` of the pointed
homotopy category (`TauCeti.CWPair.homMk_quotient_map_eq_of_homotopic`), and based maps of the same
pointed homotopy class induce homotopic maps of pairs (`TauCeti.CWPair.homotopic_pointed_map`).
These are the functors by which unreduced cohomology theories on CW pairs are compared with reduced
cohomology theories on pointed CW complexes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (quotients of CW
  pairs).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti

namespace TopPair

/-- **The pointed quotient `X/A` of a CW pair is a pointed CW complex.** -/
lemma isPointedCW_pointedQuotient {P : TopPair.{u}} (h : isCWPair P) :
    BasedTopologicalSpace.isPointedCW (pointedQuotient.obj P) := by
  obtain ⟨_, _, A, hA⟩ := (isCWPair_iff P).1 h
  have e : TopPair.ofSubset (A : Set P.fst) ≅ P := by rw [hA]; exact (isoOfSubsetRange P).symm
  refine BasedTopologicalSpace.isPointedCW_of_homeomorph
    ((BasedTopologicalSpace.isPointedCW_iff
      (pointedQuotient.obj (TopPair.ofSubset (A : Set P.fst)))).2
        ⟨A.instT2SpaceOrdinaryPairQuotient, A.instCWComplexOrdinaryPairQuotient,
          A.instFactBasepointMemSkeletonLTOneOrdinaryPairQuotient.out⟩)
    (TopCat.homeoOfIso (ordinaryPairQuotientFunctor.mapIso e)) (ordinaryPairQuotientMap_basepoint _)

end TopPair

namespace TauCeti.CWPair

/-- The functor `(X, A) ↦ X/A` from CW pairs to pointed CW complexes and based maps. For `A` empty,
`X/A` is `X` with a disjoint basepoint. -/
@[expose] def quotient : CWPair.{u} ⥤ BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopPair.pointedQuotient) fun X ↦
    TopPair.isPointedCW_pointedQuotient X.property

@[simp]
lemma quotient_obj_obj (X : CWPair.{u}) :
    (quotient.obj X).obj = TopPair.pointedQuotient.obj X.obj := rfl

@[simp]
lemma quotient_map_hom {X Y : CWPair.{u}} (f : X ⟶ Y) :
    (quotient.map f).hom = TopPair.pointedQuotient.map f.hom := rfl

/-- A map of CW pairs which induces a homeomorphism of the quotients induces an isomorphism of
pointed CW complexes. -/
lemma isIso_quotient_map_of_isHomeomorph {X Y : CWPair.{u}} (f : X ⟶ Y)
    (h : IsHomeomorph (TopPair.ordinaryPairQuotientMap f.hom)) : IsIso (quotient.map f) := by
  let e := BasedTopologicalSpace.isoOfHomeo (X := (quotient.obj X).obj) (Y := (quotient.obj Y).obj)
    h.homeomorph (TopPair.ordinaryPairQuotientMap_basepoint f.hom)
  have he : (ObjectProperty.isoMk _ e).hom = quotient.map f :=
    ObjectProperty.hom_ext _ (BasedTopologicalSpace.isoOfHomeo_hom _ _)
  exact he ▸ (ObjectProperty.isoMk _ e).isIso_hom

/-- **The pointed quotient of a CW pair is left adjoint to `X ↦ (X, *)`.** -/
def quotientAdjunction : quotient.{u} ⊣ pointed :=
  TopPair.pointedQuotientAdjunction.restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.liftCompιIso _ _ _).symm
    (ObjectProperty.liftCompιIso _ _ _).symm

/-- The unit `(X, A) ⟶ (X/A, *)` of the adjunction is the collapse map. -/
@[simp]
lemma quotientAdjunction_unit_app_hom (X : CWPair.{u}) :
    (quotientAdjunction.unit.app X).hom = TopPair.pointedQuotientAdjunction.unit.app X.obj := by
  have h := TopPair.pointedQuotientAdjunction.map_restrictFullyFaithful_unit_app
    (ObjectProperty.fullyFaithfulι TopPair.isCWPair.{u})
    (ObjectProperty.fullyFaithfulι BasedTopologicalSpace.isPointedCW.{u})
    (L := quotient) (R := pointed) (ObjectProperty.liftCompιIso _ _ _).symm
    (ObjectProperty.liftCompιIso _ _ _).symm X
  rw [quotientAdjunction]
  refine h.trans ?_
  -- The comparison isomorphisms are identities.
  exact (congrArg (TopPair.pointedQuotientAdjunction.unit.app X.obj ≫ ·)
    ((Category.comp_id _).trans (BasedTopologicalSpace.toTopPair.map_id _))).trans
      (Category.comp_id _)

/-- Based maps of pointed CW complexes are the same as maps of pairs `(X, *) ⟶ (Y, *)`. -/
def fullyFaithfulPointed : pointed.{u}.FullyFaithful where
  preimage g := ObjectProperty.homMk (BasedTopologicalSpace.fullyFaithfulToTopPair.preimage g.hom)
  map_preimage g := ObjectProperty.hom_ext _
    (BasedTopologicalSpace.fullyFaithfulToTopPair.map_preimage g.hom)
  preimage_map f := ObjectProperty.hom_ext _
    (BasedTopologicalSpace.fullyFaithfulToTopPair.preimage_map f.hom)

instance : pointed.{u}.Full := fullyFaithfulPointed.full

instance : pointed.{u}.Faithful := fullyFaithfulPointed.faithful

/-- The based map `X/A ⟶ Y` of a map of CW pairs `g : (X, A) ⟶ (Y, *)` is `g` on the image of
`X`. -/
lemma quotientAdjunction_homEquiv_symm_apply_π (X : CWPair.{u})
    (Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) (g : X ⟶ pointed.obj Y)
    (x : X.obj.fst) :
    ((quotientAdjunction.homEquiv X Y).symm g).hom.toContinuousMap (X.obj.ordinaryPairQuotientπ x) =
      TopPair.Hom.fst g.hom x := by
  have h := congrArg (fun k : X ⟶ pointed.obj Y ↦ TopPair.Hom.fst k.hom)
    ((quotientAdjunction.homEquiv_unit X Y _).symm.trans
      ((quotientAdjunction.homEquiv X Y).apply_symm_apply g))
  refine .trans ?_ (ConcreteCategory.congr_hom h x)
  refine congrArg ((quotientAdjunction.homEquiv X Y).symm g).hom.toContinuousMap ?_
  refine (ConcreteCategory.congr_hom
    (TopPair.fst_pointedQuotientAdjunction_unit_app X.obj) x).symm.trans ?_
  exact congrArg (fun k : X.obj ⟶ _ ↦ TopPair.Hom.fst k x)
    (quotientAdjunction_unit_app_hom X).symm

/-- Homotopic maps of CW pairs `(X, A) ⟶ (Y, B)` induce the same morphism `X/A ⟶ Y/B` of the pointed
homotopy category. -/
lemma homMk_quotient_map_eq_of_homotopic {X Y : CWPair.{u}} {f g : X ⟶ Y}
    (h : TopPair.Homotopic f.hom g.hom) :
    PointedCWHomotopyCat.homMk (hX := (quotient.obj X).property) (hY := (quotient.obj Y).property)
      (quotient.map f).hom = PointedCWHomotopyCat.homMk (quotient.map g).hom :=
  (PointedCWHomotopyCat.homMk_eq_homMk_iff _ _).2 h.pointedQuotient_map

/-- Based maps `X ⟶ Y` of the same pointed homotopy class induce homotopic maps of pairs
`(X, *) ⟶ (Y, *)`. -/
lemma homotopic_pointed_map {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    {f g : X ⟶ Y} (h : PointedCWHomotopyCat.homMk (hX := X.property) (hY := Y.property) f.hom =
      PointedCWHomotopyCat.homMk g.hom) :
    TopPair.Homotopic (pointed.map f).hom (pointed.map g).hom :=
  .toTopPair_map ((PointedCWHomotopyCat.homMk_eq_homMk_iff _ _).1 h)

end TauCeti.CWPair
