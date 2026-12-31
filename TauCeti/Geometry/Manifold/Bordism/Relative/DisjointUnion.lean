/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact
import TauCeti.Geometry.Manifold.Bordism.Relative.CompactSupport
import TauCeti.Geometry.Manifold.Bordism.Relative.Excision
import TauCeti.Geometry.Manifold.Bordism.Relative.Isomorphism
import TauCeti.Geometry.Manifold.Bordism.Relative.Triple

/-!
# Unoriented bordism groups of disjoint unions

The unoriented bordism groups of the disjoint union of a family of pairs `(X i, A i)` are the direct
sums of those of the members. The index set can be infinite: a compact manifold meets only finitely
many members. So the bordism groups are additive in the sense of Milnor.

The component at `i` of a class is found by excision: the bordism group of `(X i, A i)` is that of
the disjoint union relative to the union of `A i` and of all `X j` with `j ≠ i`.

## Main definitions

* `TauCeti.RelBordismGroup.sigmaEquiv`, `TauCeti.BordismGroup.sigmaEquiv`: the group of the disjoint
  union of any family of pairs, or of spaces, is the direct sum of the groups.
* `TauCeti.RelBordismGroup.sumEquiv`, `TauCeti.BordismGroup.sumEquiv`: the group of the disjoint
  union of two pairs, or of two spaces, is the product of the groups.

## Main results

* `TauCeti.RelBordismGroup.map_bijective_of_isOpenEmbedding`: excision for an open embedding.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), for the additivity axiom.
* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6) and (5.7), pp. 12–13, for the exact sequence of a pair and excision, from which this is
  deduced.
-/

public section

noncomputable section

open Function Set Topology
open scoped DirectSum

universe u v v' w

namespace TauCeti

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}
  {Y : Type w} [TopologicalSpace Y] {B : Set Y} {Z : Type*} [TopologicalSpace Z] {C : Set Z}

namespace RelBordismGroup

/-- **Excision for an open embedding** `g : X → Y`. If the interior of `B` contains the complement
of the image of `g`, then `g` induces an isomorphism from the bordism group of `(X, g⁻¹(B))` to that
of `(Y, B)`. The set `A` is `g⁻¹(B)`. -/
theorem map_bijective_of_isOpenEmbedding (g : C(X, Y)) (hg : IsOpenEmbedding g)
    (hAB : MapsTo g A B) (hBA : ∀ x, g x ∈ B → x ∈ A) (hB : (range g)ᶜ ⊆ interior B) :
    Bijective (map.{u} (n := n) g hAB) := by
  have h₁ := mapSubtype_bijective.{u} (n := n) (A := B) (B := range g) (by
    rw [hg.isOpen_range.interior_eq]
    exact eq_univ_of_forall fun y ↦ (em (y ∈ range g)).elim .inr (.inl <| hB ·))
  let e := homeomorphEquiv.{u} (n := n) (A := A) (B := Subtype.val ⁻¹' B)
    hg.toIsEmbedding.toHomeomorph fun x ↦ ⟨hBA x, fun hx ↦ hAB hx⟩
  convert h₁.comp e.bijective using 1
  ext a
  induction a with | _ s
  have he : e (mk s) = _ := (homeomorphEquiv_apply _ _ _).trans (map_mk _ _ s)
  rw [comp_apply, he, map_mk, mapSubtype_mk]
  rfl

/-! ### Splitting off an open and closed part -/

/-- The part over `X` of the classes of `(Y, B)`, for an embedding `g : X → Y` with open and closed
image. -/
private theorem exists_component (g : C(X, Y)) (hg : IsOpenEmbedding g) (hc : IsClosed (range g))
    (hAB : MapsTo g A B) (hBA : ∀ x, g x ∈ B → x ∈ A) :
    ∃ p : RelBordismGroup.{u} n Y B →+ RelBordismGroup.{u} n X A, (∀ a, p (map g hAB a) = a) ∧
      ∀ s : RelBordismCycle.{u} n Y B, (∀ x, s.f x ∉ range g) → p (mk s) = 0 := by
  let B' : Set Y := B ∪ (range g)ᶜ
  have hB : B ⊆ B' := subset_union_left
  have hAB' : MapsTo g A B' := hAB.mono_right hB
  let e := AddEquiv.ofBijective _ (map_bijective_of_isOpenEmbedding.{u} (n := n) g hg hAB'
    (fun x hx ↦ hBA x (hx.resolve_right fun h ↦ h (mem_range_self x)))
    (interior_maximal subset_union_right hc.isOpen_compl))
  refine ⟨e.symm.toAddMonoidHom.comp (mapOfSubset hB), fun a ↦ ?_, fun s hs ↦ ?_⟩
  · refine e.symm_apply_eq.2 ?_
    induction a with | _ s
    rw [map_mk, mapOfSubset_mk]
    exact (map_mk _ _ s).symm
  · refine e.symm_apply_eq.2 (.trans ?_ (map_zero e).symm)
    rw [mapOfSubset_mk]
    exact mk_eq_zero_of_forall_mem _ fun x ↦ .inr (hs x)

/-- If `Y` is the disjoint union of the images of two open embeddings `g : X → Y` and `h : Z → Y`,
then every class of `(Y, B)` is the sum of a class of `X` and a class of `Z`. -/
private theorem exists_map_add_map (g : C(X, Y)) (h : C(Z, Y)) (hg : IsOpenEmbedding g)
    (hh : IsOpenEmbedding h) (hgh : IsCompl (range g) (range h)) (hAB : MapsTo g A B)
    (hBA : ∀ x, g x ∈ B → x ∈ A) (hCB : MapsTo h C B) (hBC : ∀ z, h z ∈ B → z ∈ C)
    (a : RelBordismGroup.{u} n Y B) : ∃ x y, map g hAB x + map h hCB y = a := by
  -- the class of `X` is found by excision of the image of `Z`, in the pair `(Y, B')`
  let B' : Set Y := B ∪ range h
  have hB : B ⊆ B' := subset_union_left
  obtain ⟨x, hx⟩ := (map_bijective_of_isOpenEmbedding.{u} (n := n) g hg (hAB.mono_right hB)
    (fun x hx ↦ hBA x (hx.resolve_right (disjoint_left.1 hgh.disjoint (mem_range_self x))))
    (by rw [hgh.compl_eq]; exact interior_maximal subset_union_right hh.isOpen_range)).2
      (mapOfSubset hB a)
  -- the difference comes from `(B', B)`, and by excision of `B ∩ g(X)` from `Z`
  obtain ⟨z, hz⟩ := (exact_mapSubtype_mapOfSubset hB (a - map g hAB x)).1 (by
    rw [map_sub, ← hx, sub_eq_zero]
    induction x with | _ s
    rw [map_mk, map_mk, mapOfSubset_mk]
    rfl)
  let h' : C(Z, B') := ⟨fun z ↦ ⟨h z, .inr (mem_range_self z)⟩, by fun_prop⟩
  have hr : range h' = Subtype.val ⁻¹' range h :=
    ext fun y ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
  have hCB' : MapsTo h' C (Subtype.val ⁻¹' B) := hCB
  obtain ⟨y, rfl⟩ := (map_bijective_of_isOpenEmbedding.{u} (n := n) h'
    ⟨.of_comp h'.continuous continuous_subtypeVal hh.isEmbedding,
      hr ▸ hh.isOpen_range.preimage continuous_subtypeVal⟩ hCB' hBC (by
      rw [hr, ← preimage_compl, hgh.symm.compl_eq]
      refine interior_maximal (fun y hy ↦ ?_) (hg.isOpen_range.preimage continuous_subtypeVal)
      exact y.property.resolve_right (disjoint_left.1 hgh.disjoint hy))).2 z
  refine ⟨x, y, ?_⟩
  rw [add_comm, ← eq_sub_iff_add_eq, ← hz]
  induction y with | _ s
  rw [map_mk, map_mk, mapSubtype_mk]
  rfl

/-! ### Two members -/

variable (n A B) in
/-- **The bordism group of the disjoint union of two pairs** is the product of the groups. On the
factors the isomorphism is induced by the inclusions. -/
def sumEquiv : RelBordismGroup.{u} n X A × RelBordismGroup.{u} n Y B ≃+
    RelBordismGroup.{u} n (X ⊕ Y) (Sum.inl '' A ∪ Sum.inr '' B) :=
  let i : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
  let j : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
  have hi : MapsTo i A (Sum.inl '' A ∪ Sum.inr '' B) := fun _ hx ↦ .inl (mem_image_of_mem _ hx)
  have hj : MapsTo j B (Sum.inl '' A ∪ Sum.inr '' B) := fun _ hy ↦ .inr (mem_image_of_mem _ hy)
  .ofBijective ((map i hi).coprod (map j hj)) <| by
    have hi' (x : X) (hx : i x ∈ Sum.inl '' A ∪ Sum.inr '' B) : x ∈ A := by simpa [i] using hx
    have hj' (y : Y) (hy : j y ∈ Sum.inl '' A ∪ Sum.inr '' B) : y ∈ B := by simpa [j] using hy
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨p₁, h₁, h₁'⟩ := exists_component.{u} (n := n) i .inl isClosed_range_inl hi hi'
      obtain ⟨p₂, h₂, h₂'⟩ := exists_component.{u} (n := n) j .inr isClosed_range_inr hj hj'
      obtain ⟨a, b⟩ := p
      have ha : p₂ (map i hi a) = 0 := by
        induction a with | _ s
        rw [map_mk]
        exact h₂' _ fun x ⟨y, hy⟩ ↦ Sum.inr_ne_inl hy
      have hb : p₁ (map j hj b) = 0 := by
        induction b with | _ s
        rw [map_mk]
        exact h₁' _ fun x ⟨y, hy⟩ ↦ Sum.inl_ne_inr hy
      rw [AddMonoidHom.coprod_apply] at hp
      have hp₁ := congrArg p₁ hp
      have hp₂ := congrArg p₂ hp
      rw [map_add, map_zero, h₁, hb, add_zero] at hp₁
      rw [map_add, map_zero, h₂, ha, zero_add] at hp₂
      exact Prod.ext hp₁ hp₂
    · obtain ⟨x, y, h⟩ := exists_map_add_map.{u} (n := n) i j .inl .inr
        isCompl_range_inl_range_inr hi hi' hj hj' a
      exact ⟨(x, y), h⟩

/-- The isomorphism `sumEquiv` is the sum of the homomorphisms induced by the inclusions. -/
@[simp] theorem sumEquiv_apply (p : RelBordismGroup.{u} n X A × RelBordismGroup.{u} n Y B) :
    sumEquiv n A B p =
      map ⟨Sum.inl, continuous_inl⟩ (fun _ hx ↦ mem_union_left _ (mem_image_of_mem _ hx)) p.1 +
        map ⟨Sum.inr, continuous_inr⟩ (fun _ hy ↦ mem_union_right _ (mem_image_of_mem _ hy)) p.2 :=
  (rfl)

/-! ### Arbitrary families -/

section Sigma

variable {ι : Type v'} {X : ι → Type v} [∀ i, TopologicalSpace (X i)] {A : ∀ i, Set (X i)}

private theorem mapsTo_sigmaMk (A : ∀ i, Set (X i)) (i : ι) :
    MapsTo (ContinuousMap.sigmaMk (X := X) i) (A i) (univ.sigma A) :=
  fun _ hx ↦ ⟨mem_univ i, hx⟩

/-- The classes over finitely many members are sums of classes of the members. -/
private theorem map_subtypeVal_mem
    (S : AddSubgroup (RelBordismGroup.{u} n (Σ i, X i) (univ.sigma A)))
    (hS : ∀ i a, map (.sigmaMk i) (mapsTo_sigmaMk A i) a ∈ S) (T : Finset ι)
    (a : RelBordismGroup.{u} n {y : Σ i, X i | y.1 ∈ T} (Subtype.val ⁻¹' univ.sigma A)) :
    map (.subtypeVal _) (B := univ.sigma A) (fun _ hx ↦ hx) a ∈ S := by
  classical
  induction T using Finset.induction with
  | empty =>
    induction a with | _ s
    have : IsEmpty s.M := ⟨fun x ↦ Finset.notMem_empty _ (s.f x).property⟩
    rw [mk_eq_zero_of_isEmpty, map_zero]
    exact zero_mem _
  | insert i T hi ih =>
    let g : C(X i, {y : Σ i, X i | y.1 ∈ insert i T}) :=
      ⟨fun x ↦ ⟨⟨i, x⟩, Finset.mem_insert_self i T⟩, by fun_prop⟩
    have hT : {y : Σ i, X i | y.1 ∈ T} ⊆ {y : Σ i, X i | y.1 ∈ insert i T} :=
      fun _ hy ↦ Finset.mem_insert_of_mem hy
    let h : C({y : Σ i, X i | y.1 ∈ T}, {y : Σ i, X i | y.1 ∈ insert i T}) := .inclusion hT
    have hr : range g = Subtype.val ⁻¹' range (Sigma.mk i) :=
      ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hr' : range h = (range g)ᶜ := by
      ext y
      rw [show range h = _ from range_inclusion hT, hr, range_sigmaMk]
      exact ⟨fun hy hyi ↦ hi (mem_of_eq_of_mem (show i = y.val.1 from hyi.symm) hy),
        fun hy ↦ (Finset.mem_insert.1 y.property).resolve_left hy⟩
    have hg : IsOpenEmbedding g :=
      ⟨.of_comp g.continuous continuous_subtypeVal IsOpenEmbedding.sigmaMk.isEmbedding,
        hr ▸ isOpen_range_sigmaMk.preimage continuous_subtypeVal⟩
    have hh : IsOpenEmbedding h := ⟨.inclusion hT, by
      rw [hr', hr]
      exact (isClosed_range_sigmaMk.preimage continuous_subtypeVal).isOpen_compl⟩
    obtain ⟨x, y, rfl⟩ := exists_map_add_map.{u} (n := n) (A := A i)
      (B := Subtype.val ⁻¹' univ.sigma A) (C := Subtype.val ⁻¹' univ.sigma A) g h hg hh
      (hr' ▸ isCompl_compl) (mapsTo_sigmaMk A i) (fun _ hx ↦ hx.2) (fun _ hx ↦ hx)
      (fun _ hx ↦ hx) a
    rw [map_add]
    refine add_mem ?_ ?_
    · exact mem_of_eq_of_mem (map_map (fun _ ↦ rfl) x) (hS i x)
    · exact mem_of_eq_of_mem (map_map (fun _ ↦ rfl) y) (ih y)

variable [DecidableEq ι]

variable (n A) in
/-- The sum of the homomorphisms induced by the inclusions of the members. -/
private def ofDirectSum :
    (⨁ i, RelBordismGroup.{u} n (X i) (A i)) →+ RelBordismGroup.{u} n (Σ i, X i) (univ.sigma A) :=
  DirectSum.toAddMonoid fun i ↦ map (.sigmaMk i) (mapsTo_sigmaMk A i)

private theorem ofDirectSum_of (i : ι) (a : RelBordismGroup.{u} n (X i) (A i)) :
    ofDirectSum n A (.of _ i a) = map (.sigmaMk i) (mapsTo_sigmaMk A i) a :=
  DirectSum.toAddMonoid_of (fun i ↦ map (.sigmaMk i) (mapsTo_sigmaMk A i)) i a

private theorem ofDirectSum_bijective : Bijective (ofDirectSum.{u} n A) := by
  refine ⟨fun a b hab ↦ DirectSum.ext fun i ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨p, h, h'⟩ := exists_component.{u} (n := n) (A := A i) (B := univ.sigma A) (.sigmaMk i)
      IsOpenEmbedding.sigmaMk isClosed_range_sigmaMk (mapsTo_sigmaMk A i) fun _ hx ↦ hx.2
    have key (a) : p (ofDirectSum n A a) = a i := by
      induction a using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
      | of j b =>
        rw [ofDirectSum_of]
        obtain rfl | hij := eq_or_ne j i
        · rw [DirectSum.of_eq_same, h]
        · rw [DirectSum.of_eq_of_ne _ _ _ hij.symm]
          induction b with | _ s
          refine (congrArg p (map_mk _ _ s)).trans (h' _ fun x ⟨y, hy⟩ ↦ ?_)
          exact hij (congrArg Sigma.fst hy).symm
      | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply]
    rw [← key, hab, key]
  · refine AddMonoidHom.mem_range.1 ?_
    obtain ⟨K, hK, b, rfl⟩ := exists_isCompact_map_eq a
    -- the compact set `K` meets only finitely many members
    have hf : IsLocallyConstant fun x : K ↦ x.val.1 := (IsLocallyConstant.iff_isOpen_fiber).2
      fun i ↦ by
        have := (isOpen_range_sigmaMk (σ := X) (i := i)).preimage
          (continuous_subtypeVal (p := (· ∈ K)))
        rwa [range_sigmaMk] at this
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have hT : K ⊆ {y | y.1 ∈ hf.range_finite.toFinset} := fun x hx ↦
      hf.range_finite.mem_toFinset.2 ⟨⟨x, hx⟩, rfl⟩
    refine mem_of_eq_of_mem (map_map (fun _ ↦ rfl) b).symm <| map_subtypeVal_mem
      (ofDirectSum n A).range (fun i a ↦ ⟨.of _ i a, ofDirectSum_of i a⟩) _
      (map (.inclusion hT) (fun _ hx ↦ hx) b)

variable (n A) in
/-- **The bordism group of a disjoint union** of any family of pairs `(X i, A i)` is the direct sum
of the groups. On the summand `i` the isomorphism is induced by the inclusion of `X i`. -/
def sigmaEquiv : (⨁ i, RelBordismGroup.{u} n (X i) (A i)) ≃+
    RelBordismGroup.{u} n (Σ i, X i) (univ.sigma A) :=
  .ofBijective _ ofDirectSum_bijective

/-- On a summand the isomorphism `sigmaEquiv` is induced by the inclusion. -/
@[simp] theorem sigmaEquiv_of (i : ι) (a : RelBordismGroup.{u} n (X i) (A i)) :
    sigmaEquiv n A (.of _ i a) =
      map (.sigmaMk i) (fun _ hx ↦ mk_mem_sigma (mem_univ i) hx) a :=
  ofDirectSum_of i a

end Sigma

end RelBordismGroup

/-! ### Spaces -/

namespace BordismGroup

variable (n X Y) in
/-- **The bordism group of the disjoint union of two spaces** is the product of the groups. On the
factors the isomorphism is induced by the inclusions. -/
def sumEquiv : BordismGroup.{u} n X × BordismGroup.{u} n Y ≃+ BordismGroup.{u} n (X ⊕ Y) :=
  .ofBijective ((map ⟨Sum.inl, continuous_inl⟩).coprod (map ⟨Sum.inr, continuous_inr⟩)) <| by
    refine (Bijective.of_comp_iff' (RelBordismGroup.ofAbsolute_bijective.{u} (n := n)
      (A := Sum.inl '' (∅ : Set X) ∪ Sum.inr '' (∅ : Set Y)) (by simp)) _).1 ?_
    convert (RelBordismGroup.sumEquiv.{u} n ∅ ∅).bijective.comp
      ((RelBordismGroup.emptyEquiv n X).bijective.prodMap
        (RelBordismGroup.emptyEquiv n Y).bijective) using 1
    ext p
    simp only [comp_apply, Prod.map_apply', AddMonoidHom.coprod_apply, map_add,
      RelBordismGroup.sumEquiv_apply, RelBordismGroup.emptyEquiv_apply]
    exact congrArg₂ _ (RelBordismGroup.map_ofAbsolute _ _ _).symm
      (RelBordismGroup.map_ofAbsolute _ _ _).symm

/-- The isomorphism `sumEquiv` is the sum of the homomorphisms induced by the inclusions. -/
@[simp] theorem sumEquiv_apply (p : BordismGroup.{u} n X × BordismGroup.{u} n Y) :
    sumEquiv n X Y p =
      map ⟨Sum.inl, continuous_inl⟩ p.1 + map ⟨Sum.inr, continuous_inr⟩ p.2 := (rfl)

section Sigma

variable {ι : Type v'} [DecidableEq ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]

variable (n X) in
/-- **The bordism group of a disjoint union** of any family of spaces is the direct sum of the
groups. On the summand `i` the isomorphism is induced by the inclusion of `X i`. -/
def sigmaEquiv : (⨁ i, BordismGroup.{u} n (X i)) ≃+ BordismGroup.{u} n (Σ i, X i) :=
  .ofBijective (DirectSum.toAddMonoid fun i ↦ map (.sigmaMk i)) <| by
    refine (Bijective.of_comp_iff' (RelBordismGroup.ofAbsolute_bijective.{u} (n := n)
      (A := univ.sigma fun i ↦ (∅ : Set (X i))) (by simp)) _).1 ?_
    let e : (⨁ i, BordismGroup.{u} n (X i)) ≃+ ⨁ i, RelBordismGroup.{u} n (X i) ∅ :=
      DFinsupp.mapRange.addEquiv fun i ↦ RelBordismGroup.emptyEquiv.{u} n (X i)
    convert (RelBordismGroup.sigmaEquiv.{u} n fun i ↦ (∅ : Set (X i))).bijective.comp
      e.bijective using 1
    funext a
    induction a using DirectSum.induction_on with
    | zero => simp
    | of i b =>
      rw [comp_apply, comp_apply, DirectSum.toAddMonoid_of]
      refine (RelBordismGroup.map_ofAbsolute (A := ∅) (.sigmaMk i)
        (mapsTo_empty _ _) b).symm.trans <|
          (RelBordismGroup.sigmaEquiv_of (A := fun i ↦ (∅ : Set (X i))) i _).symm.trans
            (congrArg _ ?_)
      rw [← RelBordismGroup.emptyEquiv_apply]
      exact (DFinsupp.mapRange_single
        (hf := fun i ↦ map_zero (RelBordismGroup.emptyEquiv n (X i)))).symm
    | add a b ha hb =>
      simp only [comp_apply, map_add] at ha hb ⊢; rw [ha, hb]

/-- On a summand the isomorphism `sigmaEquiv` is induced by the inclusion. -/
@[simp] theorem sigmaEquiv_of (i : ι) (a : BordismGroup.{u} n (X i)) :
    sigmaEquiv n X (.of _ i a) = map (.sigmaMk i) a :=
  (AddEquiv.ofBijective_apply ..).trans <|
    DirectSum.toAddMonoid_of (fun i ↦ map (.sigmaMk (X := X) i)) i a

end Sigma

end BordismGroup

end TauCeti
