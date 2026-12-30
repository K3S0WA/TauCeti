/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WeakEquivalence
import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWMappingCylinder
import TauCeti.Topology.CWComplex.Classical.Amalgam
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Homotopy pushouts of pointed CW complexes as unions of subcomplexes

Let `X` be a Hausdorff CW complex based at a `0`-cell, and `A`, `B` subcomplexes containing the
basepoint with `A ∪ B = X`. In the pointed homotopy category the square of the inclusions of
`A ∩ B`, `A`, `B` and `X` is a homotopy pushout. This file proves the two facts for which homotopy
pushouts are used:

* **it is a weak pushout** (`TauCeti.PointedCWHomotopyCat.exists_desc_of_sup_eq_top`): classes
  `A ⟶ Z` and `B ⟶ Z` which agree on `A ∩ B` come from a class `X ⟶ Z`, by the homotopy extension
  property of `A ∩ B` in `A`;
* **every span is of this form** (`TauCeti.PointedCWHomotopyCat.exists_subcomplexes_of_span`): for
  `T ⟵ S ⟶ U` there are `X`, `A` and `B` such that the inclusions of `A ∩ B` into `A` and `B` are
  isomorphic to the two maps of the span. For cellular representatives, `X` is the double mapping
  cylinder.

So a property of a functor on homotopy pushouts can be tested on unions of two subcomplexes, which
is the form in which it is known for cohomology theories.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (mapping cylinders
  and the homotopy extension property) and Section 4.E, the Mayer–Vietoris axiom.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex unitInterval

namespace TauCeti.PointedCWHomotopyCat

open BasedTopologicalSpace

/-- Let `A` and `B` be closed sets covering `Z`, such that `D = A ∩ B` has the homotopy extension
property in `A`. If maps `a` on `A` and `b` on `B` have homotopic restrictions to `D`, then `b`
extends to a map on `Z` whose restriction to `A` is homotopic to `a`, by a homotopy extending the
given one. -/
private theorem exists_extension_homotopy_of_union_eq_univ {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {A B D : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hDA : D ⊆ A) (hDB : D ⊆ B) (hD : A ∩ B ⊆ D)
    (hE : HasHomotopyExtensionProperty (Subtype.val ⁻¹' D : Set A)) (a : C(A, W)) (b : C(B, W))
    (H : (a.comp (.inclusion hDA)).Homotopy (b.comp (.inclusion hDB))) :
    ∃ (d : C(Z, W)) (G : a.Homotopy (d.restrict A)), d.restrict B = b ∧
      ∀ t (x : D), G (t, ⟨x, hDA x.property⟩) = H (t, x) := by
  have hDc : IsClosed D := (subset_inter hDA hDB).antisymm hD ▸ hA.inter hB
  let e : C((Subtype.val ⁻¹' D : Set A), D) := ⟨fun x ↦ ⟨x, x.property⟩, by fun_prop⟩
  obtain ⟨a', G, hG⟩ := hE.exists_homotopy_of_restrict (hDc.preimage continuous_subtypeVal) a
    (H.compContinuousMap e)
  have hG' (t : I) (x : D) : G (t, ⟨x, hDA x.property⟩) = H (t, x) :=
    hG t ⟨⟨x, hDA x.property⟩, x.property⟩
  -- The end of the extended homotopy agrees with `b` on `D`, so they glue.
  have hab (x : A) (y : B) (hxy : (x : Z) = y) : a' x = b y := by
    have hx : (x : Z) ∈ D := hD ⟨x.property, hxy ▸ y.property⟩
    have h := hG' 1 ⟨x, hx⟩
    rw [G.apply_one, H.apply_one] at h
    exact h.trans (congrArg b (Subtype.ext hxy))
  have hcover : range (Subtype.val : A → Z) ∪ range (Subtype.val : B → Z) = univ := by
    simpa using hAB
  let d := ContinuousMap.glueClosedEmbeddings a' b hA.isClosedEmbedding_subtypeVal
    hB.isClosedEmbedding_subtypeVal hcover hab
  have hd : d.restrict A = a' := ContinuousMap.ext
    (ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ hcover hab)
  exact ⟨d, G.cast rfl hd.symm, ContinuousMap.ext
    (ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ hcover hab), hG'⟩

section Union

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [hX : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  {A B : CWComplex.Subcomplex (univ : Set X.carrier)} (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B)

/-- **The union of two subcomplexes is a weak pushout along their intersection.** Pointed homotopy
classes on `A` and `B` which agree on `A ∩ B` are the restrictions of a class on `X = A ∪ B`. -/
theorem exists_desc_of_sup_eq_top (hAB : A ⊔ B = ⊤) {Z : PointedCWHomotopyCat.{u}}
    (a : ofSubcomplex X A hA ⟶ Z) (b : ofSubcomplex X B hB ⟶ Z)
    (h : ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left ≫ a =
      ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right ≫ b) :
    ∃ d : ofCWComplex X ⟶ Z, ofSubcomplexι X A hA ≫ d = a ∧ ofSubcomplexι X B hB ≫ d = b := by
  obtain ⟨α, rfl⟩ := homMk_surjective (hY := Z.property) a
  obtain ⟨β, rfl⟩ := homMk_surjective (hY := Z.property) b
  obtain ⟨H⟩ := (homMk_eq_homMk_iff _ _).1 <|
    (homMk_comp (hZ := Z.property) _ α).trans (h.trans (homMk_comp (hZ := Z.property) _ β).symm)
  have hE : HasHomotopyExtensionProperty (Subtype.val ⁻¹' (A ⊓ B : CWComplex.Subcomplex _) :
      Set (A : Set X.carrier)) := by
    simpa using (Subcomplex.ofLE (inf_le_left : A ⊓ B ≤ A)).hasHomotopyExtensionProperty
  have hcover : (A : Set X.carrier) ∪ B = univ := by simpa using congrArg SetLike.coe hAB
  obtain ⟨d, G, hdB, hG⟩ := exists_extension_homotopy_of_union_eq_univ A.closed B.closed hcover
    (inf_le_left : A ⊓ B ≤ A) (inf_le_right : A ⊓ B ≤ B) subset_rfl hE α.toContinuousMap
    β.toContinuousMap (H.toHomotopy.cast (Hom.toContinuousMap_comp _ _)
      (Hom.toContinuousMap_comp _ _))
  have hd₀ : d X.basepoint = Z.obj.as.basepoint :=
    (DFunLike.congr_fun hdB ⟨X.basepoint, hB⟩).trans β.map_basepoint
  have hG₀ (t : I) : G (t, ⟨X.basepoint, hA⟩) = α.toContinuousMap ⟨X.basepoint, hA⟩ :=
    (hG t ⟨X.basepoint, hA, hB⟩).trans ((H.eq_fst t rfl).trans (Hom.comp_apply _ _ _))
  let δ : X ⟶ Z.obj.as := ⟨d, hd₀⟩
  have hδ {E : Set X.carrier} (hE : X.basepoint ∈ E) :
      (Hom.comp δ (ofSubsetι X hE)).toContinuousMap = d.restrict E :=
    (Hom.toContinuousMap_comp _ _).trans
      (ContinuousMap.ext fun x ↦ congrArg d (ofSubsetι_apply X hE x))
  refine ⟨homMk (hY := Z.property) δ, (homMk_comp (hZ := Z.property) _ δ).symm.trans ?_,
    (homMk_comp (hZ := Z.property) _ δ).symm.trans ?_⟩
  · refine (homMk_eq_homMk_iff _ _).2 (.symm ?_)
    rw [hδ]
    exact ⟨{ G with prop' := by rintro t _ rfl; exact hG₀ t }⟩
  · exact congrArg homMk (Hom.ext ((hδ hB).trans hdB))

end Union

/-- **Gluing two pointed CW complexes along a common subcomplex.** Let `i : S ⟶ M` and `j : S ⟶ N`
be based closed embeddings of a based space onto subcomplexes, such that the skeleta of `M` pull
back into those of `N`. Then there is a pointed CW complex `X` which is the union of subcomplexes
`M` and `N` with intersection `S`. -/
private theorem exists_glue_of_isClosedEmbedding {S M N : BasedTopologicalSpace.{u}}
    [T2Space M.carrier] [CWComplex (univ : Set M.carrier)] [T2Space N.carrier]
    [CWComplex (univ : Set N.carrier)] [Fact (N.basepoint ∈ skeletonLT (univ : Set N.carrier) 1)]
    {A : CWComplex.Subcomplex (univ : Set M.carrier)}
    {B : CWComplex.Subcomplex (univ : Set N.carrier)} (i : S ⟶ M) (j : S ⟶ N)
    (hi : IsClosedEmbedding i.toContinuousMap) (hj : IsClosedEmbedding j.toContinuousMap)
    (hA : range i.toContinuousMap = A) (hB : range j.toContinuousMap = B)
    (hij : ∀ (n : ℕ) (s : S.carrier),
      i.toContinuousMap s ∈ skeletonLT (univ : Set M.carrier) n →
        j.toContinuousMap s ∈ skeletonLT (univ : Set N.carrier) n) :
    ∃ (X : BasedTopologicalSpace.{u}) (_ : T2Space X.carrier)
      (_ : CWComplex (univ : Set X.carrier))
      (_ : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1))
      (A' B' : CWComplex.Subcomplex (univ : Set X.carrier)) (p : M ⟶ X) (q : N ⟶ X),
        IsClosedEmbedding p.toContinuousMap ∧ IsClosedEmbedding q.toContinuousMap ∧
        Hom.comp p i = Hom.comp q j ∧ range p.toContinuousMap = A' ∧
        range q.toContinuousMap = B' ∧
        range (Hom.comp p i).toContinuousMap = (A' ⊓ B' : CWComplex.Subcomplex (univ : Set _)) ∧
        A' ⊔ B' = ⊤ := by
  let e : S.carrier ≃ₜ (A : Set M.carrier) := hi.isEmbedding.toHomeomorph.trans (.setCongr hA)
  let g : TopCat.of (A : Set M.carrier) ⟶ TopCat.of N.carrier :=
    TopCat.ofHom (j.toContinuousMap.comp e.symm.toContinuousMap)
  have hge (s : S.carrier) : g (e s) = j.toContinuousMap s :=
    congrArg j.toContinuousMap (e.symm_apply_apply s)
  have h := IsPushout.of_hasPushout
    (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set M.carrier))) g
  have hgS (n : ℕ) (x : A) (hx : x.val ∈ skeletonLT (univ : Set M.carrier) n) :
      g x ∈ skeletonLT (univ : Set N.carrier) n := by
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [hge]
    exact hij n s hx
  have hgc : IsClosedEmbedding g := hj.comp e.symm.isClosedEmbedding
  have hgB : range g = B := (e.symm.surjective.range_comp _).trans hB
  have hT := h.t2Space_of_subcomplex
  let cw := h.cwComplexOfSubcomplex hgS
  obtain ⟨A', hA'⟩ := h.exists_subcomplex_coe_eq_range_inl hgS hgB
  obtain ⟨B', hB'⟩ := h.exists_subcomplex_coe_eq_range_inr hgS
  let p := pushout.inl (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set M.carrier))) g
  let q := pushout.inr (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set M.carrier))) g
  have hpq (s : S.carrier) : p (i.toContinuousMap s) = q (j.toContinuousMap s) :=
    (h.w_apply (e s)).trans (congrArg q (hge s))
  let P : TopCat.{u} := pushout (TopCat.ofHom (ContinuousMap.subtypeVal (A : Set M.carrier))) g
  let X : BasedTopologicalSpace.{u} := ⟨P, q N.basepoint⟩
  have hp₀ : p M.basepoint = q N.basepoint := by
    rw [← i.map_basepoint, hpq, j.map_basepoint]
  have hX : X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1 :=
    (h.mem_skeletonLT_cwComplexOfSubcomplex_iff hgS).2 Fact.out
  refine ⟨X, hT, cw, ⟨hX⟩, A', B', ⟨p.hom, hp₀⟩, ⟨q.hom, rfl⟩,
    TopCat.isClosedEmbedding_of_isPushout h hgc,
    TopCat.isClosedEmbedding_of_isPushout h.flip A.closed.isClosedEmbedding_subtypeVal,
    Hom.ext (ContinuousMap.ext fun s ↦ ?_), hA'.symm, hB'.symm, ?_, ?_⟩
  · rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp]
    exact hpq s
  · rw [Hom.toContinuousMap_comp, RelCWComplex.Subcomplex.coe_inf, hA', hB']
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, (hpq s).symm⟩⟩
    · rintro _ ⟨⟨x, rfl⟩, y, hxy⟩
      obtain ⟨a, -, rfl⟩ := (TopCat.inl_eq_inr_iff_of_isPushout h.flip hgc.injective y x).1 hxy
      exact ⟨e.symm a, congrArg (fun a ↦ p a.val) (e.apply_symm_apply a)⟩
  · refine SetLike.coe_injective ?_
    rw [RelCWComplex.Subcomplex.coe_sup, hA', hB']
    exact TopCat.range_union_range_of_isPushout h

section Embedding

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  {A B : CWComplex.Subcomplex (univ : Set X.carrier)} (hA : X.basepoint ∈ A) (hAB : A ≤ B)
  {Z W : BasedTopologicalSpace.{u}} (hZ : isPointedCW Z) (hW : isPointedCW W) (l : Z ⟶ W)
  (k : W ⟶ X) (i : Z ⟶ X) (hi : IsEmbedding i.toContinuousMap)
  (hk : IsEmbedding k.toContinuousMap)

/-- If based embeddings `l : Z ⟶ W` and `W ⟶ X` identify `Z` and `W` with subcomplexes `A ⊆ B` of
`X`, then a composite of the class of `l` with an isomorphism is isomorphic to the inclusion of `A`
into `B`. -/
private lemma ofSubcomplexHomOfLE_comp_isoOfSubcomplex_symm_trans
    (hr : range i.toContinuousMap = A) (hr' : range k.toContinuousMap = B) (hl : Hom.comp k l = i)
    {T : PointedCWHomotopyCat.{u}} (e : of W hW ≅ T) {f : of Z hZ ⟶ T}
    (hf : homMk l ≫ e.hom = f) :
    ofSubcomplexHomOfLE X hA hAB ≫
        ((isoOfSubcomplex X B (hAB hA) hW k hk hr').symm ≪≫ e).hom =
      (isoOfSubcomplex X A hA hZ i hi hr).symm.hom ≫ f := by
  have h : (isoOfSubcomplex X A hA hZ i hi hr).hom ≫ ofSubcomplexHomOfLE X hA hAB =
      homMk l ≫ (isoOfSubcomplex X B (hAB hA) hW k hk hr').hom := by
    subst hl
    rw [isoOfSubcomplex_hom, isoOfSubcomplex_hom, ← homMk_comp, ← homMk_comp]
    refine congrArg homMk (Hom.ext ((Hom.toContinuousMap_comp _ _).trans
      (.trans ?_ (Hom.toContinuousMap_comp _ _).symm)))
    exact ContinuousMap.ext fun z ↦ Subtype.ext (Hom.comp_apply k l z)
  rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.trans_hom, Iso.symm_hom, reassoc_of% h,
    Iso.hom_inv_id_assoc, hf]

end Embedding

/-- **Every span is the intersection of two subcomplexes**, up to isomorphism: for pointed homotopy
classes `f : S ⟶ T` and `g : S ⟶ U` there are a pointed CW complex `X` and subcomplexes `A` and `B`
with `A ∪ B = X` such that `T ⟵ S ⟶ U` is isomorphic to `A ⟵ A ∩ B ⟶ B`. -/
theorem exists_subcomplexes_of_span {S T U : PointedCWHomotopyCat.{u}} (f : S ⟶ T) (g : S ⟶ U) :
    ∃ (X : BasedTopologicalSpace.{u}) (_ : T2Space X.carrier)
      (_ : CWComplex (univ : Set X.carrier))
      (_ : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1))
      (A B : CWComplex.Subcomplex (univ : Set X.carrier))
      (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B)
      (e : ofSubcomplex X (A ⊓ B) ⟨hA, hB⟩ ≅ S) (e₁ : ofSubcomplex X A hA ≅ T)
      (e₂ : ofSubcomplex X B hB ≅ U), A ⊔ B = ⊤ ∧
        ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left ≫ e₁.hom = e.hom ≫ f ∧
        ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right ≫ e₂.hom = e.hom ≫ g := by
  obtain ⟨_, _, hS⟩ := (isPointedCW_iff _).1 S.property
  have : Fact (S.obj.as.basepoint ∈ skeletonLT (univ : Set S.obj.as.carrier) 1) := ⟨hS⟩
  obtain ⟨M, _, _, _, A, i, e₁, hi, hA, hiS, hf⟩ := exists_isClosedEmbedding_of_hom S.obj.as f
  obtain ⟨N, _, _, _, B, j, e₂, hj, hB, hjS, hg⟩ := exists_isClosedEmbedding_of_hom S.obj.as g
  obtain ⟨X, _, _, _, A', B', p, q, hp, hq, hpq, hpA, hqB, hD, hAB⟩ :=
    exists_glue_of_isClosedEmbedding i j hi hj hA hB fun n s h ↦ (hjS n s).2 ((hiS n s).1 h)
  have hA' : X.basepoint ∈ A' := hpA.subset ⟨_, p.map_basepoint⟩
  have hB' : X.basepoint ∈ B' := hqB.subset ⟨_, q.map_basepoint⟩
  have hM := isPointedCW_of_cwComplex M Fact.out
  have hN := isPointedCW_of_cwComplex N Fact.out
  have hi' : IsEmbedding (Hom.comp p i).toContinuousMap := by
    rw [Hom.toContinuousMap_comp]
    exact hp.isEmbedding.comp hi.isEmbedding
  exact ⟨X, _, _, _, A', B', hA', hB',
    (isoOfSubcomplex X (A' ⊓ B') ⟨hA', hB'⟩ S.property (Hom.comp p i) hi' hD).symm,
    (isoOfSubcomplex X A' hA' hM p hp.isEmbedding hpA).symm ≪≫ e₁,
    (isoOfSubcomplex X B' hB' hN q hq.isEmbedding hqB).symm ≪≫ e₂, hAB,
    ofSubcomplexHomOfLE_comp_isoOfSubcomplex_symm_trans X _ inf_le_left _ hM i p _ _ _ hD hpA rfl
      e₁ (ObjectProperty.hom_ext _ hf),
    ofSubcomplexHomOfLE_comp_isoOfSubcomplex_symm_trans X _ inf_le_right _ hN j q _ _ _ hD hqB
      hpq.symm e₂ (ObjectProperty.hom_ext _ hg)⟩

end TauCeti.PointedCWHomotopyCat
