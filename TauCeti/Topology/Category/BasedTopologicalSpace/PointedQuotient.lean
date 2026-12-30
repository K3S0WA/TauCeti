/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
import TauCeti.Topology.Category.TopPair
import TauCeti.Topology.Homotopy.Quotient

/-!
# The based quotient of a pair as a left adjoint

The quotient `X/A` of a pair of spaces, based at the collapsed point, is a functor
`TopPair.pointedQuotient` from pairs to based spaces. It is left adjoint to the functor
`Y ↦ (Y, *)` (`TopPair.pointedQuotientAdjunction`): a based map `X/A ⟶ Y` is a map of pairs
`(X, A) ⟶ (Y, *)`. The unit of the adjunction is the collapse `(X, A) ⟶ (X/A, *)`.

For `A` empty the quotient is `X` with a disjoint basepoint
(`TopPair.pointedQuotientInclIso`).

Both functors preserve homotopies. Homotopic maps of pairs `(X, A) ⟶ (Y, B)` induce maps
`X/A ⟶ Y/B` which are homotopic relative to the basepoint (`TopPair.Homotopic.pointedQuotient_map`),
and based maps which are homotopic relative to the basepoint induce homotopic maps of pairs
(`TopPair.Homotopic.toTopPair_map`). The first statement holds for all pairs of spaces, since the
product of a quotient map with the unit interval is a quotient map.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (quotient spaces).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti Topology

namespace TopPair

/-- The functor `(X, A) ↦ X/A` from pairs of spaces to based spaces. The quotient is based at the
collapsed point. -/
@[expose, implicit_reducible] def pointedQuotient : TopPair.{u} ⥤ BasedTopologicalSpace.{u} where
  obj P := ⟨P.ordinaryPairQuotient, P.ordinaryPairQuotientBasepoint⟩
  map f := ⟨(ordinaryPairQuotientMap f).hom, ordinaryPairQuotientMap_basepoint f⟩
  map_id P := by
    refine BasedTopologicalSpace.Hom.ext ?_
    rw [BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]
    exact congrArg TopCat.Hom.hom (ordinaryPairQuotientMap_id P)
  map_comp f g := by
    refine BasedTopologicalSpace.Hom.ext ?_
    rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp]
    exact congrArg TopCat.Hom.hom (ordinaryPairQuotientMap_comp f g)

@[simp]
lemma pointedQuotient_obj_carrier (P : TopPair.{u}) :
    (pointedQuotient.obj P).carrier = P.ordinaryPairQuotient := rfl

@[simp]
lemma pointedQuotient_obj_basepoint (P : TopPair.{u}) :
    (pointedQuotient.obj P).basepoint = P.ordinaryPairQuotientBasepoint := rfl

@[simp]
lemma pointedQuotient_map_toContinuousMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    (pointedQuotient.map f).toContinuousMap = (ordinaryPairQuotientMap f).hom := rfl

/-- For a subspace of a based space the quotient is
`TauCeti.BasedTopologicalSpace.pairQuotient`. -/
lemma pointedQuotient_obj_ofSubset (X : BasedTopologicalSpace.{u}) (A : Set X.carrier) :
    pointedQuotient.obj (ofSubset (X := TopCat.of X.carrier) A) = X.pairQuotient A := rfl

/-! ### The adjunction -/

/-- Based maps `X/A ⟶ Y` are maps of pairs `(X, A) ⟶ (Y, *)`. -/
def pointedQuotientHomEquiv (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u}) :
    (pointedQuotient.obj P ⟶ Y) ≃ (P ⟶ BasedTopologicalSpace.toTopPair.obj Y) where
  toFun f := TopPair.ofHom (P.ordinaryPairQuotientπ ≫ TopCat.ofHom f.toContinuousMap)
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) <| by
      ext a
      exact ((congrArg f.toContinuousMap (P.ordinaryPairQuotientπ_map a)).trans
        f.map_basepoint).symm
  invFun g := ⟨(P.ordinaryPairQuotientDesc (Hom.fst g) Y.basepoint fun a ↦
    (Hom.w_apply g a).symm).hom, P.ordinaryPairQuotientDesc_basepoint _ _ _⟩
  left_inv f := BasedTopologicalSpace.Hom.ext <| congrArg TopCat.Hom.hom <|
    ordinaryPairQuotient_hom_ext (g := TopCat.ofHom f.toContinuousMap)
      (P.ordinaryPairQuotientπ_desc _ _ _)
      ((P.ordinaryPairQuotientDesc_basepoint _ _ _).trans f.map_basepoint.symm)
  right_inv g := hom_ext_of_fst _ (P.ordinaryPairQuotientπ_desc _ _ _)

@[simp]
lemma fst_pointedQuotientHomEquiv_apply (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u})
    (f : pointedQuotient.obj P ⟶ Y) : Hom.fst (pointedQuotientHomEquiv P Y f) =
      P.ordinaryPairQuotientπ ≫ TopCat.ofHom f.toContinuousMap := (rfl)

/-- The based map `X/A ⟶ Y` of a map of pairs `g : (X, A) ⟶ (Y, *)` is `g` on the image of `X`. -/
lemma pointedQuotientHomEquiv_symm_apply_π (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u})
    (g : P ⟶ BasedTopologicalSpace.toTopPair.obj Y) (x : P.fst) :
    ((pointedQuotientHomEquiv P Y).symm g).toContinuousMap (P.ordinaryPairQuotientπ x) =
      Hom.fst g x :=
  ordinaryPairQuotientπ_desc_apply _ _ _ _ x

/-- Based maps out of `X/A` agree if they agree on the image of `X`. -/
lemma pointedQuotient_hom_ext {P : TopPair.{u}} {Y : BasedTopologicalSpace.{u}}
    {f g : pointedQuotient.obj P ⟶ Y}
    (h : ∀ x, f.toContinuousMap (P.ordinaryPairQuotientπ x) =
      g.toContinuousMap (P.ordinaryPairQuotientπ x)) : f = g :=
  (pointedQuotientHomEquiv P Y).injective <| hom_ext_of_fst _ <| TopCat.ext h

/-- **The based quotient of a pair is left adjoint to `Y ↦ (Y, *)`.** -/
def pointedQuotientAdjunction :
    pointedQuotient.{u} ⊣ BasedTopologicalSpace.toTopPair.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pointedQuotientHomEquiv
      homEquiv_naturality_left_symm {P Q Y} f g := pointedQuotient_hom_ext fun x ↦ by
        rw [pointedQuotientHomEquiv_symm_apply_π, BasedTopologicalSpace.comp_eq_hom_comp]
        exact ((BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          (congrArg ((pointedQuotientHomEquiv Q Y).symm g).toContinuousMap
            (ordinaryPairQuotientπ_naturality_apply f x)).trans <|
              pointedQuotientHomEquiv_symm_apply_π Q Y g _).symm
      homEquiv_naturality_right {P Y Z} f g := hom_ext_of_fst _ <| by
        rw [fst_pointedQuotientHomEquiv_apply, BasedTopologicalSpace.comp_eq_hom_comp,
          BasedTopologicalSpace.Hom.toContinuousMap_comp]
        -- Both sides are the map `x ↦ g (f (π x))` of underlying spaces.
        rfl }

@[simp]
lemma pointedQuotientAdjunction_homEquiv (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u}) :
    pointedQuotientAdjunction.homEquiv P Y = pointedQuotientHomEquiv P Y := by
  rw [pointedQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit `(X, A) ⟶ (X/A, *)` of the adjunction is the collapse map. -/
@[simp]
lemma fst_pointedQuotientAdjunction_unit_app (P : TopPair.{u}) :
    Hom.fst (pointedQuotientAdjunction.unit.app P) = P.ordinaryPairQuotientπ := by
  rw [← Adjunction.homEquiv_id, pointedQuotientAdjunction_homEquiv,
    fst_pointedQuotientHomEquiv_apply, BasedTopologicalSpace.id_eq_hom_id,
    BasedTopologicalSpace.Hom.toContinuousMap_id]
  exact Category.comp_id _

/-- A map of pairs `(X, *) ⟶ (Y, *)` is a based map `X ⟶ Y`. -/
def _root_.TauCeti.BasedTopologicalSpace.fullyFaithfulToTopPair :
    BasedTopologicalSpace.toTopPair.{u}.FullyFaithful where
  preimage g := ⟨(Hom.fst g).hom, (Hom.w_apply g PUnit.unit).symm⟩
  map_preimage _ := hom_ext_of_fst _ rfl
  preimage_map _ := rfl

instance : BasedTopologicalSpace.toTopPair.{u}.Full :=
  BasedTopologicalSpace.fullyFaithfulToTopPair.full

instance : BasedTopologicalSpace.toTopPair.{u}.Faithful :=
  BasedTopologicalSpace.fullyFaithfulToTopPair.faithful

/-! ### The quotient by the empty subspace -/

/-- The map `X/∅ ⟶ X₊` induced by the inclusion `X ⟶ X₊`. -/
private def quotientInclToAddBasepoint (X : TopCat.{u}) :
    pointedQuotient.obj (ofTopCat X) ⟶ BasedTopologicalSpace.addBasepoint.obj X :=
  (pointedQuotientHomEquiv _ _).symm <| TopPair.ofHom (BasedTopologicalSpace.addBasepointInr X)
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext a; exact a.elim)

private lemma quotientInclToAddBasepoint_π (X : TopCat.{u}) (x : X) :
    (quotientInclToAddBasepoint X).toContinuousMap ((ofTopCat X).ordinaryPairQuotientπ x) =
      .inr x := by
  rw [quotientInclToAddBasepoint]
  exact (pointedQuotientHomEquiv_symm_apply_π (ofTopCat X)
    (BasedTopologicalSpace.addBasepoint.obj X) _ x).trans
      (BasedTopologicalSpace.addBasepointInr_apply X x)

/-- The quotient of `X` by the empty subspace is `X` with a disjoint basepoint, naturally in `X`. -/
def pointedQuotientInclIso :
    incl ⋙ pointedQuotient.{u} ≅ BasedTopologicalSpace.addBasepoint :=
  NatIso.ofComponents (fun X ↦
    { hom := quotientInclToAddBasepoint X
      inv := ⟨⟨Sum.elim (fun _ ↦ (ofTopCat X).ordinaryPairQuotientBasepoint)
        (ofTopCat X).ordinaryPairQuotientπ, by fun_prop⟩, rfl⟩
      hom_inv_id := pointedQuotient_hom_ext fun x ↦
        (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          (congrArg (Sum.elim (fun _ ↦ (ofTopCat X).ordinaryPairQuotientBasepoint)
            (ofTopCat X).ordinaryPairQuotientπ) (quotientInclToAddBasepoint_π X x)).trans <|
              (BasedTopologicalSpace.Hom.id_apply (X := pointedQuotient.obj (ofTopCat X))
                ((ofTopCat X).ordinaryPairQuotientπ x)).symm
      inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦
        (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <| .trans (by
          rcases x with _ | x
          · exact BasedTopologicalSpace.Hom.map_basepoint_apply _
          · exact quotientInclToAddBasepoint_π X x) (BasedTopologicalSpace.Hom.id_apply x).symm })
    fun {X Y} f ↦ pointedQuotient_hom_ext fun x ↦
      (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
        (congrArg (quotientInclToAddBasepoint Y).toContinuousMap
          (ordinaryPairQuotientπ_naturality_apply (incl.map f) x)).trans <|
        (quotientInclToAddBasepoint_π Y (f x)).trans <|
          .symm <| (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
            congrArg (BasedTopologicalSpace.addBasepoint.map f).toContinuousMap
              (quotientInclToAddBasepoint_π X x)

/-- On the image of `X` the isomorphism `X/∅ ≅ X₊` is the inclusion of `X`. -/
lemma pointedQuotientInclIso_hom_app_π (X : TopCat.{u}) (x : X) :
    (pointedQuotientInclIso.hom.app X).toContinuousMap
      ((ofTopCat X).ordinaryPairQuotientπ x) = .inr x := by
  rw [pointedQuotientInclIso]
  exact quotientInclToAddBasepoint_π X x

/-- On `X` the inverse of the isomorphism `X/∅ ≅ X₊` is the collapse map `X ⟶ X/∅`. -/
lemma pointedQuotientInclIso_inv_app_inr (X : TopCat.{u}) (x : X) :
    (pointedQuotientInclIso.inv.app X).toContinuousMap (.inr x) =
      (ofTopCat X).ordinaryPairQuotientπ x := by
  rw [pointedQuotientInclIso]
  -- The inverse is `Sum.elim` of the basepoint and the collapse map.
  rfl

/-! ### Homotopies -/

/-- Homotopic maps of pairs `(X, A) ⟶ (Y, B)` induce maps `X/A ⟶ Y/B` which are homotopic relative
to the basepoint. -/
lemma Homotopic.pointedQuotient_map {P Q : TopPair.{u}} {f g : P ⟶ Q} (h : Homotopic f g) :
    (pointedQuotient.map f).toContinuousMap.HomotopicRel (pointedQuotient.map g).toContinuousMap
      {(pointedQuotient.obj P).basepoint} := by
  obtain ⟨H⟩ := h
  have hH (t) (x : P.fst) (hx : x ∈ Set.range P.map) :
      Q.ordinaryPairQuotientπ (H.fst (t, x)) = Q.ordinaryPairQuotientBasepoint := by
    obtain ⟨a, rfl⟩ := hx
    exact (congrArg _ (H.w_apply' a t)).trans (Q.ordinaryPairQuotientπ_map _)
  let F (k : P ⟶ Q) : C(P.fst ⊕ PUnit.{u + 1}, Q.ordinaryPairQuotient) :=
    ⟨Sum.elim (fun x ↦ Q.ordinaryPairQuotientπ (Hom.fst k x))
      fun _ ↦ Q.ordinaryPairQuotientBasepoint, by fun_prop⟩
  let G : (F f).Homotopy (F g) :=
    { toFun p := p.2.elim (fun x ↦ Q.ordinaryPairQuotientπ (H.fst (p.1, x)))
        fun _ ↦ Q.ordinaryPairQuotientBasepoint
      continuous_toFun := by
        refine Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1
          (continuous_sum_dom.2 ⟨?_, ?_⟩)
        · exact Q.ordinaryPairQuotientπ.hom.continuous.comp H.fst.continuous
        · exact continuous_const
      map_zero_left x := by cases x <;> simp [F]
      map_one_left x := by cases x <;> simp [F] }
  let K := P.isQuotientMap_ordinaryPairQuotient.liftHomotopy G
    (g₀ := (ordinaryPairQuotientMap f).hom) (g₁ := (ordinaryPairQuotientMap g).hom) (by
      rintro t (x | x) (y | y) hxy
      · obtain rfl | ⟨hx, hy⟩ := (P.ordinaryPairQuotientπ_eq_iff x y).1 hxy
        · rfl
        · exact (hH t x hx).trans (hH t y hy).symm
      · exact hH t x ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).1 hxy)
      · exact (hH t y ((P.ordinaryPairQuotientπ_eq_basepoint_iff y).1 hxy.symm)).symm
      · rfl)
    (by rintro (x | x) <;> simp [F]) (by rintro (x | x) <;> simp [F])
  refine ⟨K, ?_⟩
  rintro t _ rfl
  exact (Topology.IsQuotientMap.liftHomotopy_apply _ G _ _ _ t (.inr PUnit.unit)).trans
    (ordinaryPairQuotientMap_basepoint f).symm

/-- Based maps `X ⟶ Y` which are homotopic relative to the basepoint induce homotopic maps of pairs
`(X, *) ⟶ (Y, *)`. -/
lemma Homotopic.toTopPair_map {X Y : BasedTopologicalSpace.{u}} {f g : X ⟶ Y}
    (h : f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint}) :
    Homotopic (BasedTopologicalSpace.toTopPair.map f) (BasedTopologicalSpace.toTopPair.map g) := by
  obtain ⟨H⟩ := h
  exact ⟨{ fst := H.toHomotopy, snd := .refl _, w := by
            ext ⟨x, t⟩
            exact (H.eq_fst _ rfl).trans f.map_basepoint }⟩

end TopPair
