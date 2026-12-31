/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.PairQuotient
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.PairConnecting
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Pair
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The boundary map of a CW pair

For a CW pair `(X, A)`, where `A` may be empty, the quotient `X/A` is the mapping cone of
`A₊ ⟶ X₊` in the pointed homotopy category
(`TauCeti.CWPair.isIso_quotient_map_coneToPointedQuotient`). Collapsing `X₊` in the cone gives the
**boundary map** `X/A ⟶ Σ(A₊)` (`TauCeti.CWPair.boundary`), natural in all maps of CW pairs.

The space `X₊` is a CW complex based at a `0`-cell, in which the image `B` of `A₊` is a subcomplex.
The sequence `A₊ ⟶ X₊ ⟶ X/A ⟶ Σ(A₊)` is isomorphic to the cofiber sequence
`B ⟶ X₊ ⟶ X₊/B ⟶ ΣB` of this based CW pair (`TauCeti.CWPair.exists_iso_pairConnecting`), so
what is known for a subcomplex containing the basepoint holds for all CW pairs. This is how an
unreduced theory with `Eⁿ(X, A) = Rⁿ(X/A)` is obtained from a reduced theory `R`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (collapsing a
  contractible subcomplex, and mapping cones), and Section 4.3 (the cofiber sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.CWPair

open TopPair BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

/-! ### The CW structure of `X₊` -/

/-- The quotient `X/D` for the empty subcomplex `D` is homeomorphic to `X₊ = X/∅`. -/
private lemma exists_homeomorph_quotient_bot (X : TopCat.{u}) [CWComplex (univ : Set X)] :
    ∃ e : (TopPair.ofSubset ((⊥ : CWComplex.Subcomplex (univ : Set X)) :
        Set X)).ordinaryPairQuotient ≃ₜ (ofTopCat X).ordinaryPairQuotient,
      e (TopPair.ofSubset ((⊥ : CWComplex.Subcomplex (univ : Set X)) :
        Set X)).ordinaryPairQuotientBasepoint = (ofTopCat X).ordinaryPairQuotientBasepoint ∧
      ∀ x, e ((TopPair.ofSubset ((⊥ : CWComplex.Subcomplex (univ : Set X)) :
        Set X)).ordinaryPairQuotientπ x) = (ofTopCat X).ordinaryPairQuotientπ x := by
  have h : ((⊥ : CWComplex.Subcomplex (univ : Set X)) : Set X) = range (ofTopCat X).map :=
    Subcomplex.coe_bot.trans (range_eq_empty (ι := PEmpty) _).symm
  rw [h]
  let e := TopCat.homeoOfIso (ordinaryPairQuotientFunctor.mapIso (isoOfSubsetRange (ofTopCat X)))
  exact ⟨e.symm, e.symm_apply_eq.2 (ordinaryPairQuotientMap_basepoint _).symm, fun x ↦
    e.symm_apply_eq.2 ((congrArg _ (isoOfSubsetRange_hom_fst_apply (ofTopCat X) x)).symm.trans
      (ordinaryPairQuotientπ_naturality_apply (isoOfSubsetRange (ofTopCat X)).hom x).symm)⟩

/-- For a CW complex `X` the space `X₊` is a CW complex with the basepoint as a `0`-cell, and a
subcomplex of `X` together with the basepoint is a subcomplex of `X₊`. -/
private lemma exists_cwComplex_ordinaryPairQuotient (X : TopCat.{u}) [T2Space X]
    [CWComplex (univ : Set X)] (A : CWComplex.Subcomplex (univ : Set X)) :
    ∃ (_ : T2Space (ofTopCat X).ordinaryPairQuotient)
      (_ : CWComplex (univ : Set (ofTopCat X).ordinaryPairQuotient)),
      (ofTopCat X).ordinaryPairQuotientBasepoint ∈
        skeletonLT (univ : Set (ofTopCat X).ordinaryPairQuotient) 1 ∧
      ∃ B : CWComplex.Subcomplex (univ : Set (ofTopCat X).ordinaryPairQuotient),
        (B : Set (ofTopCat X).ordinaryPairQuotient) =
          insert (ofTopCat X).ordinaryPairQuotientBasepoint
            ((ofTopCat X).ordinaryPairQuotientπ '' (A : Set X)) := by
  obtain ⟨e, he₀, he⟩ := exists_homeomorph_quotient_bot X
  let D : CWComplex.Subcomplex (univ : Set X) := ⊥
  have hC : e '' univ = univ := image_univ_of_surjective e.surjective
  have hD : e '' ∅ = ∅ := image_empty _
  let _ : RelCWComplex (univ : Set (ofTopCat X).ordinaryPairQuotient) ∅ :=
    e.isClosedEmbedding.relCWComplex hC hD
  let _ : CWComplex (univ : Set (ofTopCat X).ordinaryPairQuotient) := RelCWComplex.toCWComplex _
  have : T2Space (ofTopCat X).ordinaryPairQuotient := e.symm.isEmbedding.t2Space
  have hπ (x : X) : (ofTopCat X).ordinaryPairQuotientπ x ∈
      insert (ofTopCat X).ordinaryPairQuotientBasepoint
        ((ofTopCat X).ordinaryPairQuotientπ '' (A : Set X)) ↔ x ∈ A := by
    refine ⟨?_, fun hx ↦ .inr ⟨x, hx, rfl⟩⟩
    rintro (h | ⟨y, hy, h⟩)
    · exact (((ofTopCat X).ordinaryPairQuotientπ_eq_basepoint_iff x).1 h).choose.elim
    · obtain rfl | h := ((ofTopCat X).ordinaryPairQuotientπ_eq_iff y x).1 h
      exacts [hy, h.1.choose.elim]
  refine ⟨inferInstance, inferInstance, ?_, Subcomplex.ofIsClosed (E := insert _ _) ?_
    (empty_subset _) (subset_univ _) fun n j hj ↦ ?_, Subcomplex.coe_ofIsClosed ..⟩
  · rw [← SetLike.mem_coe, e.isClosedEmbedding.coe_skeletonLT_relCWComplex hC hD 1, ← he₀]
    exact mem_image_of_mem e D.instFactBasepointMemSkeletonLTOneOrdinaryPairQuotient.out
  · refine (ofTopCat X).isQuotientMap_ordinaryPairQuotient.isClosed_preimage.1
      (isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩)
    exact (congrArg IsClosed (Set.ext hπ)).mpr A.closed
  · rw [e.isClosedEmbedding.openCell_relCWComplex hC hD] at hj ⊢
    generalize e.isClosedEmbedding.relCWComplexCellEquiv hC hD n j = c at hj ⊢
    obtain ⟨c | c, rfl⟩ := (D.ordinaryPairQuotientCellEquiv n).symm.surjective c
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact .inl ((congrArg e (D.map_ordinaryPairQuotientCellEquiv_symm_inl c x)).trans he₀)
    · rw [D.openCell_ordinaryPairQuotientCellEquiv_symm_inr] at hj ⊢
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxA⟩ := hj
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [he, hπ] at hxA ⊢
      exact (A.mem_I_iff_of_mem_openCell hy).1 ((A.mem_I_iff_of_mem_openCell hx).2 hxA)

/-- **The based CW pair of a CW pair.** For a CW pair `(X, A)`, the space `X₊` is a CW complex based
at a `0`-cell, and the image of `A₊` is a subcomplex. -/
lemma exists_cwComplex_pointedQuotient (X : CWPair.{u}) :
    ∃ (_ : T2Space (pointedQuotient.obj (ofTopCat X.obj.fst)).carrier)
      (_ : CWComplex (univ : Set (pointedQuotient.obj (ofTopCat X.obj.fst)).carrier)),
      (pointedQuotient.obj (ofTopCat X.obj.fst)).basepoint ∈
        skeletonLT (univ : Set (pointedQuotient.obj (ofTopCat X.obj.fst)).carrier) 1 ∧
      ∃ B : CWComplex.Subcomplex (univ : Set (pointedQuotient.obj (ofTopCat X.obj.fst)).carrier),
        (B : Set (pointedQuotient.obj (ofTopCat X.obj.fst)).carrier) =
          range (pointedQuotientι X.obj).toContinuousMap := by
  obtain ⟨_, _, A, hA⟩ := (isCWPair_iff X.obj).1 X.property
  rw [range_pointedQuotientι, ← hA]
  exact exists_cwComplex_ordinaryPairQuotient X.obj.fst A

/-- `TopPair.pointedQuotientRangeIso` and `TopPair.pairQuotientRangeIso` for a set `S` equal to the
image of `A₊`. -/
private lemma exists_iso_range (P : TopPair.{u})
    {S : Set (pointedQuotient.obj (ofTopCat P.fst)).carrier}
    (hS : S = range (pointedQuotientι P).toContinuousMap)
    (hb : (pointedQuotient.obj (ofTopCat P.fst)).basepoint ∈ S) :
    ∃ (β : BasedTopologicalSpace.ofSubset _ S hb ≅ pointedQuotient.obj (ofTopCat P.snd))
      (γ : BasedTopologicalSpace.pairQuotient (pointedQuotient.obj (ofTopCat P.fst)) S ≅
        pointedQuotient.obj P)
      (h : β.hom ≫ pointedQuotientι P = ofSubsetι _ hb ≫ 𝟙 _),
      BasedTopologicalSpace.pairQuotientπ _ hb ≫ γ.hom = pointedQuotientπ P ∧
      toPairQuotient _ hb ≫ γ.hom = functor.map (Arrow.homMk (f := Arrow.mk (ofSubsetι _ hb))
        (g := Arrow.mk (pointedQuotientι P)) β.hom (𝟙 _) h) ≫ coneToPointedQuotient P := by
  subst hS
  refine ⟨(pointedQuotientRangeIso P).symm, pairQuotientRangeIso P,
    ((Iso.inv_comp_eq _).2 (pointedQuotientRangeIso_hom_comp_ofSubsetι P).symm).trans
      (Category.comp_id _).symm, pairQuotientπ_comp_pairQuotientRangeIso_hom P, ?_⟩
  refine .trans ?_ (congrArg (_ ≫ ·) (map_comp_toPairQuotient P))
  refine .trans ?_ (Category.assoc _ _ _)
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  refine (functor.map_id (Arrow.mk (ofSubsetι _ hb))).symm.trans
    (.trans (congrArg functor.map ?_) (functor.map_comp _ _))
  ext1
  · exact (Iso.inv_hom_id _).symm
  · exact (Category.id_comp _).symm

/-! ### The boundary map -/

/-- The functor `(X, A) ↦ X/A` from CW pairs to the pointed homotopy category of pointed CW
complexes. -/
abbrev homotopyQuotient : CWPair.{u} ⥤ PointedCWHomotopyCat.{u} :=
  quotient ⋙ PointedCWHomotopyCat.quotient

/-- Homotopic maps of CW pairs induce the same morphism of the pointed homotopy category. -/
lemma homotopyQuotient_map_eq_of_homotopic {X Y : CWPair.{u}} {f g : X ⟶ Y}
    (h : TopPair.Homotopic f.hom g.hom) : homotopyQuotient.map f = homotopyQuotient.map g :=
  homMk_quotient_map_eq_of_homotopic h

/-- **The quotient of a CW pair is a mapping cone.** For a CW pair `(X, A)`, collapsing the cone is
an isomorphism from the mapping cone of `A₊ ⟶ X₊` to `X/A` in the pointed homotopy category. -/
theorem isIso_quotient_map_coneToPointedQuotient (X : CWPair.{u}) :
    IsIso (PointedHomotopyCat.quotient.map (coneToPointedQuotient X.obj)) := by
  obtain ⟨_, _, -, B, hB⟩ := X.exists_cwComplex_pointedQuotient
  have hb := hB.superset (basepoint_mem_range_pointedQuotientι X.obj)
  obtain ⟨β, γ, h, -, hγ⟩ := exists_iso_range X.obj hB hb
  have h₁ : IsIso (PointedHomotopyCat.quotient.map (toPairQuotient _ hb)) := by
    rw [← PointedHomotopyCat.coneIsoPairQuotient_hom _ hb B.hasHomotopyExtensionProperty_of_univ]
    infer_instance
  have h₂ : IsIso (Arrow.homMk (f := Arrow.mk (ofSubsetι _ hb))
      (g := Arrow.mk (pointedQuotientι X.obj)) β.hom (𝟙 _) h) :=
    (Arrow.isoMk (f := Arrow.mk (ofSubsetι _ hb)) (g := Arrow.mk (pointedQuotientι X.obj))
      β (Iso.refl _) h).isIso_hom
  have h₃ := congrArg PointedHomotopyCat.quotient.map hγ
  rw [Functor.map_comp, Functor.map_comp] at h₃
  exact IsIso.of_isIso_fac_left h₃.symm

/-- Collapsing `X₊` in the mapping cone of `A₊ ⟶ X₊` is natural in the pair. -/
private lemma quotient_map_collapse_naturality {a b : Arrow BasedTopologicalSpace.{u}} (s : a ⟶ b) :
    PointedHomotopyCat.quotient.map (functor.map s) ≫
        PointedHomotopyCat.quotient.map (collapse b.hom) =
      PointedHomotopyCat.quotient.map (collapse a.hom) ≫
        PointedHomotopyCat.quotient.map (reducedSuspension.map s.left) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  have h := collapseNatTrans.naturality s
  rw [collapseNatTrans_app, collapseNatTrans_app] at h
  exact congrArg _ h

/-- **The boundary map** `X/A ⟶ Σ(A₊)` of a CW pair in the pointed homotopy category, natural in all
maps of CW pairs: the inverse of the isomorphism from the mapping cone of `A₊ ⟶ X₊` to `X/A`,
followed by the collapse of `X₊`. -/
def boundary : homotopyQuotient.{u} ⟶
    subspace ⋙ homotopyQuotient ⋙ PointedCWHomotopyCat.reducedSuspension where
  app X := ObjectProperty.homMk
    ((@asIso _ _ _ _ _ X.isIso_quotient_map_coneToPointedQuotient).inv ≫
      PointedHomotopyCat.quotient.map (collapse (pointedQuotientι X.obj)))
  naturality X Y f := by
    have := X.isIso_quotient_map_coneToPointedQuotient
    have := Y.isIso_quotient_map_coneToPointedQuotient
    refine ObjectProperty.hom_ext _ <|
      (cancel_epi (PointedHomotopyCat.quotient.map (coneToPointedQuotient X.obj))).1 ?_
    have h := congrArg PointedHomotopyCat.quotient.map (map_comp_coneToPointedQuotient f.hom)
    rw [Functor.map_comp, Functor.map_comp] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans
      ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc
      (asIso (PointedHomotopyCat.quotient.map (coneToPointedQuotient Y.obj))) _)).trans ?_
    refine (quotient_map_collapse_naturality (pointedQuotientιMap f.hom)).trans ?_
    refine .trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm
    exact (Iso.hom_inv_id_assoc
      (asIso (PointedHomotopyCat.quotient.map (coneToPointedQuotient X.obj))) _).symm

/-- The boundary map is characterized by its composite with the collapse of the cone, which is the
collapse of `X₊`. -/
@[reassoc]
theorem quotient_map_coneToPointedQuotient_comp_boundary_app_hom (X : CWPair.{u}) :
    PointedHomotopyCat.quotient.map (coneToPointedQuotient X.obj) ≫ (boundary.app X).hom =
      PointedHomotopyCat.quotient.map (collapse (pointedQuotientι X.obj)) := by
  have := X.isIso_quotient_map_coneToPointedQuotient
  exact Iso.hom_inv_id_assoc (asIso (PointedHomotopyCat.quotient.map
    (coneToPointedQuotient X.obj))) _

/-- **The cofiber sequence of a CW pair is that of a based CW pair.** For a CW pair `(X, A)`, the
sequence `A₊ ⟶ X₊ ⟶ X/A ⟶ Σ(A₊)` is isomorphic to the sequence `B ⟶ Y ⟶ Y/B ⟶ ΣB` of a CW complex
`Y` based at a `0`-cell and a subcomplex `B` containing the basepoint. -/
theorem exists_iso_pairConnecting (X : CWPair.{u}) :
    ∃ (Y : BasedTopologicalSpace.{u}) (_ : T2Space Y.carrier)
      (_ : CWComplex (univ : Set Y.carrier))
      (_ : Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1))
      (B : CWComplex.Subcomplex (univ : Set Y.carrier)) (hB : Y.basepoint ∈ B)
      (α : PointedCWHomotopyCat.ofCWComplex Y ≅ homotopyQuotient.obj (ambient.obj X))
      (β : PointedCWHomotopyCat.ofSubcomplex Y B hB ≅ homotopyQuotient.obj (subspace.obj X))
      (γ : PointedCWHomotopyCat.pairQuotient Y B ≅ homotopyQuotient.obj X),
      PointedCWHomotopyCat.ofSubcomplexι Y B hB ≫ α.hom =
        β.hom ≫ homotopyQuotient.map (subspaceι.app X) ∧
      PointedCWHomotopyCat.pairQuotientπ Y B hB ≫ γ.hom =
        α.hom ≫ homotopyQuotient.map (ambientπ.app X) ∧
      PointedCWHomotopyCat.pairConnecting Y B hB ≫
          PointedCWHomotopyCat.reducedSuspension.map β.hom = γ.hom ≫ boundary.app X := by
  obtain ⟨_, _, h₀, B, hB⟩ := X.exists_cwComplex_pointedQuotient
  have : Fact _ := ⟨h₀⟩
  have hb := hB.superset (basepoint_mem_range_pointedQuotientι X.obj)
  obtain ⟨β, γ, h, hγ, hγ'⟩ := exists_iso_range X.obj hB hb
  refine ⟨pointedQuotient.obj (ofTopCat X.obj.fst), ‹_›, ‹_›, this, B, hb, Iso.refl _,
    ObjectProperty.isoMk _ (PointedHomotopyCat.quotient.mapIso β),
    ObjectProperty.isoMk _ (PointedHomotopyCat.quotient.mapIso γ), ?_, ?_, ?_⟩
  · refine (Category.comp_id _).trans (ObjectProperty.hom_ext _ ?_)
    refine (congrArg PointedHomotopyCat.quotient.map (h.trans (Category.comp_id _)).symm).trans
      ((PointedHomotopyCat.quotient.map_comp _ _).trans ?_)
    exact congrArg (fun f : _ ⟶ ofTopCat X.obj.fst ↦ _ ≫
      PointedHomotopyCat.quotient.map (pointedQuotient.map f)) (subspaceι_app_hom X).symm
  · refine .trans (ObjectProperty.hom_ext _ ?_) (Category.id_comp _).symm
    exact (PointedHomotopyCat.quotient.map_comp _ _).symm.trans
      (congrArg PointedHomotopyCat.quotient.map (hγ.trans
        (congrArg pointedQuotient.map (ambientπ_app_hom X)).symm))
  · have h₁ : IsIso (PointedHomotopyCat.quotient.map (toPairQuotient _ hb)) := by
      rw [← PointedHomotopyCat.coneIsoPairQuotient_hom _ hb B.hasHomotopyExtensionProperty_of_univ]
      infer_instance
    refine ObjectProperty.hom_ext _
      ((cancel_epi (PointedHomotopyCat.quotient.map (toPairQuotient _ hb))).1 ?_)
    have h₂ := congrArg PointedHomotopyCat.quotient.map hγ'
    rw [Functor.map_comp, Functor.map_comp] at h₂
    refine (PointedCWHomotopyCat.quotient_map_toPairQuotient_comp_pairConnecting_hom_assoc
      _ B hb _).trans (.trans ?_
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans
          (Category.assoc _ _ _))))
    refine .trans ?_ (congrArg (_ ≫ ·)
      X.quotient_map_coneToPointedQuotient_comp_boundary_app_hom).symm
    refine .trans ?_ (quotient_map_collapse_naturality (Arrow.homMk
      (f := Arrow.mk (ofSubsetι _ hb)) (g := Arrow.mk (pointedQuotientι X.obj)) β.hom (𝟙 _)
      h)).symm
    exact congrArg (_ ≫ ·) (congrArg (·.hom) (PointedCWHomotopyCat.reducedSuspension_map_homMk
      (hX := isPointedCW_ofSubset _ h₀ B hb) (hY := (quotient.obj (subspace.obj X)).property)
      β.hom))

end TauCeti.CWPair
