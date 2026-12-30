/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.HomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.PairQuotient
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Opposite
import TauCeti.Topology.CWComplex.Classical.SubcomplexCone
import TauCeti.Topology.Category.TopPair
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Collapse

/-!
# The relative groups of a CW pair and its quotient

For an unreduced cohomology theory `E` with values in an abelian category and a CW pair `(X, A)`,
the collapse `(X, A) ⟶ (X/A, *)` induces an isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)`, natural in the pair
(`TauCeti.UnreducedCohomologyTheory.quotientIso`). The dual statement for homology is
`TauCeti.UnreducedHomologyTheory.quotientIso`. For `A` empty, `X/A` is `X` with a disjoint
basepoint.

The proof attaches a cone to `X` along `A`. The pair `(X, A)` is obtained by excision from the pair
`(X ∪ CA, CA)`, and the collapse `X ∪ CA → X/A` is a homotopy equivalence, as is the map `CA → *`.
By the five lemma
(`TauCeti.UnreducedCohomologyTheory.isIso_map_of_isIso_map_ambient_of_isIso_map_subspace`) a map of
pairs which is a homotopy equivalence on both spaces induces isomorphisms of relative groups
(`TauCeti.UnreducedCohomologyTheory.isIso_map_of_homotopyEquiv`). The homotopies need not be
homotopies of pairs.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1 (the homology of a
  good pair and of its quotient, and the use of `X ∪ CA`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology
open scoped ContinuousMap

namespace TauCeti

namespace CWPair

/-- Let `W` be the union of closed subsets `X` and `K` with `X ∩ K = A`. The map `W → X/A` which
is the collapse on `X` and constant on `K` is a quotient map, and it identifies only the points
of `K`. -/
private lemma exists_collapse (P : TopPair.{u}) {W : Type u} [TopologicalSpace W] {K : Set W}
    [Nonempty K] {f : C(P.fst, W)} (hf : IsClosedEmbedding f) (hK : IsClosed K)
    (hSK : range f ∪ K = univ) (hfK : ∀ x, f x ∈ K ↔ x ∈ range P.map) :
    ∃ r : C(W, P.ordinaryPairQuotient), IsQuotientMap r ∧
      (∀ x, r (f x) = P.ordinaryPairQuotientπ x) ∧
      (∀ w ∈ K, r w = P.ordinaryPairQuotientBasepoint) ∧
      ∀ x y, r x = r y ↔ x = y ∨ x ∈ K ∧ y ∈ K := by
  let r : C(W, P.ordinaryPairQuotient) :=
    ContinuousMap.glueClosedEmbeddings P.ordinaryPairQuotientπ.hom
      (.const K P.ordinaryPairQuotientBasepoint) hf hK.isClosedEmbedding_subtypeVal
      (by rwa [Subtype.range_coe]) fun x k hx ↦
        (P.ordinaryPairQuotientπ_eq_basepoint_iff x).2 ((hfK x).1 (hx ▸ k.property))
  have hr₁ (x) : r (f x) = P.ordinaryPairQuotientπ x :=
    ContinuousMap.glueClosedEmbeddings_apply_left ..
  have hr₂ (k : K) : r k = P.ordinaryPairQuotientBasepoint :=
    ContinuousMap.glueClosedEmbeddings_apply_right (j := ((↑) : K → W)) (p := k) ..
  have hrq : ⇑r ∘ f = P.ordinaryPairQuotientπ := funext hr₁
  have hr₀ (w : W) : r w = P.ordinaryPairQuotientBasepoint ↔ w ∈ K := by
    refine ⟨fun hw ↦ ?_, fun hw ↦ hr₂ ⟨w, hw⟩⟩
    obtain hw' | hw' := hSK.superset (mem_univ w)
    · obtain ⟨x, rfl⟩ := hw'
      exact (hfK x).2 ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).1 ((hr₁ x).symm.trans hw))
    · exact hw'
  have hr : IsQuotientMap r := by
    -- `X` and a point of the cone together already map onto the quotient by a quotient map.
    obtain ⟨k⟩ := ‹Nonempty K›
    refine .of_comp (f := Sum.elim f fun _ : PUnit.{u + 1} ↦ (k : W)) (by fun_prop)
      (map_continuous r) ?_
    rw [Sum.comp_elim, hrq, show ⇑r ∘ (fun _ : PUnit.{u + 1} ↦ (k : W)) = fun _ ↦
      P.ordinaryPairQuotientBasepoint from funext fun _ ↦ hr₂ k]
    exact P.isQuotientMap_ordinaryPairQuotient
  refine ⟨r, hr, hr₁, fun w ↦ (hr₀ w).2, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
  · by_cases hx : x ∈ K
    · exact .inr ⟨hx, (hr₀ y).1 (hxy.symm.trans ((hr₀ x).2 hx))⟩
    · have hy : y ∉ K := fun hy ↦ hx ((hr₀ x).1 (hxy.trans ((hr₀ y).2 hy)))
      obtain ⟨x, rfl⟩ := (hSK.superset (mem_univ x)).resolve_right hx
      obtain ⟨y, rfl⟩ := (hSK.superset (mem_univ y)).resolve_right hy
      rw [hr₁, hr₁] at hxy
      obtain h | ⟨h, -⟩ := (P.ordinaryPairQuotientπ_eq_iff x y).1 hxy
      exacts [.inl (congrArg f h), (hx ((hfK x).2 h)).elim]
  · rintro (rfl | ⟨hx, hy⟩)
    exacts [rfl, ((hr₀ x).2 hx).trans ((hr₀ y).2 hy).symm]

/-- For a CW pair `(X, A)` there are a Hausdorff CW complex `W`, constructed as `X ∪ CA`,
subcomplexes `S` and `K` with union `W`, an isomorphism `(X, A) ≅ (S, S ∩ K)` and a map
`r : (W, K) ⟶ (X/A, *)` which is a homotopy equivalence on both spaces and restricts to the collapse
of `(X, A)`. -/
private lemma exists_excision_homotopyEquiv (X : CWPair.{u}) :
    ∃ (W : TopCat.{u}) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (S K : CWComplex.Subcomplex (univ : Set W)) (_ : (S ∪ K : Set W) = univ)
      (i : X ≅ ofLE (A := S ⊓ K) (B := S) inter_subset_left)
      (r : ofSubcomplex W K ⟶ pointed.obj (quotient.obj X))
      (e₁ : (ofSubcomplex W K).obj.fst ≃ₕ (pointed.obj (quotient.obj X)).obj.fst)
      (e₂ : (ofSubcomplex W K).obj.snd ≃ₕ (pointed.obj (quotient.obj X)).obj.snd),
      e₁.toFun = (TopPair.Hom.fst r.hom).hom ∧ e₂.toFun = (TopPair.Hom.snd r.hom).hom ∧
        i.hom ≫ excision S K ≫ r = quotientAdjunction.unit.app X := by
  obtain ⟨_, _, A, hA⟩ := (TopPair.isCWPair_iff _).1 X.property
  obtain ⟨W, _, _, _, S, K, f, hf, hS, hSK, hK, _⟩ := exists_cwComplex_union_contractible A
  have hSK' : range f ∪ K = univ := hS ▸ hSK
  have hfK (x : X.obj.fst) : f x ∈ K ↔ x ∈ range X.obj.map := by
    rw [← hA]; exact Set.ext_iff.1 hK x
  obtain ⟨r, hr, hr₁, hr₂, hrK⟩ := exists_collapse X.obj hf K.closed hSK' hfK
  let Q : CWPair.{u} := ofLE (X := TopCat.of W) (A := S ⊓ K) (B := S) inter_subset_left
  have hK' := RelCWComplex.Subcomplex.hasHomotopyExtensionProperty_of_univ K
  let e₂ : K ≃ₕ PUnit.{u + 1} := (ContractibleSpace.hequiv K PUnit).some
  let ρ : ofSubcomplex (TopCat.of W) K ⟶ pointed.obj (quotient.obj X) :=
    ObjectProperty.homMk <| TopPair.ofHom (TopCat.ofHom r) (TopCat.ofHom (.const _ PUnit.unit))
      (TopCat.ext fun k : K ↦ (hr₂ k k.property).symm)
  let ψ₁ : X.obj.fst ⟶ Q.obj.fst := TopCat.ofHom ⟨fun x ↦ ⟨f x, hS.subset ⟨x, rfl⟩⟩, by fun_prop⟩
  let ψ₂ : X.obj.snd ⟶ Q.obj.snd := TopCat.ofHom
    ⟨fun a ↦ ⟨f (X.obj.map a), hS.subset ⟨_, rfl⟩, (hfK _).2 ⟨a, rfl⟩⟩, by fun_prop⟩
  -- The square commutes by definition: both composites are `f` on the points of `A`.
  let ψ : X ⟶ Q := ObjectProperty.homMk <| TopPair.ofHom ψ₁ ψ₂ (TopCat.ext fun _ ↦ rfl)
  have : IsIso ψ := by
    have : IsIso (TopPair.Hom.fst ψ.hom) :=
      (TopCat.isoOfHomeo (X := X.obj.fst) (Y := TopCat.of (S : Set W))
        (hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS))).isIso_hom
    have : IsIso ((ObjectProperty.ι _).map ψ) :=
      TopPair.isIso_of_isIso_fst_of_surjective_snd ψ.hom fun y ↦ by
        obtain ⟨x, hx⟩ := hS.superset y.property.1
        obtain ⟨a, rfl⟩ := (hfK x).1 (hx ▸ y.property.2)
        exact ⟨a, Subtype.ext hx⟩
    exact isIso_of_reflects_iso ψ (ObjectProperty.ι _)
  refine ⟨TopCat.of W, _, _, S, K, hSK, asIso ψ, ρ, hK'.collapseHomotopyEquiv hr hrK, e₂,
    ContinuousMap.ext (hK'.collapseHomotopyEquiv_apply hr hrK), ?_, ?_⟩
  · ext; exact Subsingleton.elim (α := PUnit) _ _
  · refine ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_))
    rw [quotientAdjunction_unit_app_hom, TopPair.fst_pointedQuotientAdjunction_unit_app]
    exact (congrArg r (excision_hom_fst_apply (X := TopCat.of W) S K (ψ₁ x))).trans (hr₁ x)

end CWPair

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C]

section HomotopyEquiv

variable [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C)

/-- A map of CW pairs with an inverse up to homotopy of pairs induces isomorphisms. -/
private lemma isIso_map_of_homotopic (n : ℤ) {X Y : CWPair.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : TopPair.Homotopic (f ≫ g).hom (𝟙 X.obj))
    (hgf : TopPair.Homotopic (g ≫ f).hom (𝟙 Y.obj)) :
    IsIso ((E.E n).map f.op) :=
  ⟨(E.E n).map g.op,
    ((E.E n).map_comp _ _).symm.trans ((E.map_eq_of_homotopic n (g := 𝟙 Y) hgf).trans
      ((E.E n).map_id _)),
    ((E.E n).map_comp _ _).symm.trans ((E.map_eq_of_homotopic n (g := 𝟙 X) hfg).trans
      ((E.E n).map_id _))⟩

/-- Homotopic maps of spaces are homotopic as maps of the pairs `(X, ∅)`. -/
private lemma homotopic_incl_map {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) : TopPair.Homotopic (TopPair.incl.map f) (TopPair.incl.map g) :=
  ⟨{ fst := h.some, snd := .refl _, w := by ext ⟨x, -⟩; exact x.elim }⟩

/-- A homotopy equivalence of spaces induces isomorphisms of absolute groups. -/
private lemma isIso_map_incl_map (n : ℤ) {A B : TopCat.{u}} (hA : (TopPair.incl.obj A).isCWPair)
    (hB : (TopPair.incl.obj B).isCWPair) (f : A ⟶ B) (e : A ≃ₕ B) (he : e.toFun = f.hom) :
    IsIso ((E.E n).map (ObjectProperty.homMk (TopPair.incl.map f) :
      (⟨_, hA⟩ : CWPair.{u}) ⟶ ⟨_, hB⟩).op) := by
  refine E.isIso_map_of_homotopic n _ (ObjectProperty.homMk (TopPair.incl.map
    (TopCat.ofHom e.invFun))) ?_ ?_
  · have h := homotopic_incl_map (f := f ≫ TopCat.ofHom e.invFun) (g := 𝟙 A) 
      (by rw [TopCat.hom_comp, ← he]; exact e.left_inv)
    rwa [TopPair.incl.map_comp, TopPair.incl.map_id] at h
  · have h := homotopic_incl_map (f := TopCat.ofHom e.invFun ≫ f) (g := 𝟙 B) 
      (by rw [TopCat.hom_comp, ← he]; exact e.right_inv)
    rwa [TopPair.incl.map_comp, TopPair.incl.map_id] at h

end HomotopyEquiv

variable [Abelian C] (E : UnreducedCohomologyTheory.{u} C)

/-- The exact sequence `Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X, A) → Eⁿ⁺¹(X) → Eⁿ⁺¹(A)` of a CW pair. -/
private abbrev fiveTerm (n : ℤ) (X : CWPair.{u}) : ComposableArrows C 4 :=
  .mk₄ ((E.E n).map (CWPair.subspaceι.app X).op) ((E.δ n).app (op X))
    ((E.E (n + 1)).map (CWPair.ambientπ.app X).op) ((E.E (n + 1)).map (CWPair.subspaceι.app X).op)

private lemma exact_fiveTerm (n : ℤ) (X : CWPair.{u}) : (E.fiveTerm n X).Exact :=
  ComposableArrows.exact_of_δ₀ (E.exact_subspace n X) <|
    ComposableArrows.exact_of_δ₀ (E.exact_pair n X) (E.exact_ambient (n + 1) X)

/-- **The five lemma for CW pairs.** A map of CW pairs `(X, A) ⟶ (Y, B)` which induces isomorphisms
of the absolute groups of `X` and `Y`, and of those of `A` and `B`, induces isomorphisms of the
relative groups. -/
theorem isIso_map_of_isIso_map_ambient_of_isIso_map_subspace {X Y : CWPair.{u}} (f : X ⟶ Y)
    (h₁ : ∀ n, IsIso ((E.E n).map (CWPair.ambient.map f).op))
    (h₂ : ∀ n, IsIso ((E.E n).map (CWPair.subspace.map f).op)) (n : ℤ) :
    IsIso ((E.E n).map f.op) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hι (k : ℤ) : (E.E k).map (CWPair.subspaceι.app Y).op ≫
      (E.E k).map (CWPair.subspace.map f).op =
        (E.E k).map (CWPair.ambient.map f).op ≫ (E.E k).map (CWPair.subspaceι.app X).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, CWPair.subspaceι.naturality]
  have hπ : (E.E (m + 1)).map (CWPair.ambientπ.app Y).op ≫
      (E.E (m + 1)).map (CWPair.ambient.map f).op =
        (E.E (m + 1)).map f.op ≫ (E.E (m + 1)).map (CWPair.ambientπ.app X).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, CWPair.ambientπ.naturality,
      Functor.id_map]
  let φ : E.fiveTerm m Y ⟶ E.fiveTerm m X :=
    ComposableArrows.homMk₄ ((E.E m).map (CWPair.ambient.map f).op)
      ((E.E m).map (CWPair.subspace.map f).op) ((E.E (m + 1)).map f.op)
      ((E.E (m + 1)).map (CWPair.ambient.map f).op) ((E.E (m + 1)).map (CWPair.subspace.map f).op)
      (hι m) ((E.δ m).naturality f.op).symm hπ (hι (m + 1))
  have := h₁ m
  have := h₂ (m + 1)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (E.exact_fiveTerm m Y) (E.exact_fiveTerm m X)
    φ (inferInstanceAs (Epi ((E.E m).map (CWPair.ambient.map f).op))) (h₂ m) (h₁ (m + 1))
    (inferInstanceAs (Mono ((E.E (m + 1)).map (CWPair.subspace.map f).op)))

/-- A map of CW pairs `(X, A) ⟶ (Y, B)` whose maps `X ⟶ Y` and `A ⟶ B` are homotopy equivalences
induces isomorphisms of relative groups. The homotopies need not be homotopies of pairs. -/
theorem isIso_map_of_homotopyEquiv (n : ℤ) {X Y : CWPair.{u}} (f : X ⟶ Y)
    (e₁ : X.obj.fst ≃ₕ Y.obj.fst) (h₁ : e₁.toFun = (TopPair.Hom.fst f.hom).hom)
    (e₂ : X.obj.snd ≃ₕ Y.obj.snd) (h₂ : e₂.toFun = (TopPair.Hom.snd f.hom).hom) :
    IsIso ((E.E n).map f.op) :=
  E.isIso_map_of_isIso_map_ambient_of_isIso_map_subspace f
    (fun k ↦ E.isIso_map_incl_map k (CWPair.ambient.obj X).property (CWPair.ambient.obj Y).property
      _ e₁ h₁)
    (fun k ↦ E.isIso_map_incl_map k (CWPair.subspace.obj X).property
      (CWPair.subspace.obj Y).property _ e₂ h₂) n

/-- **The relative groups of a CW pair are the groups of its quotient.** The collapse
`(X, A) ⟶ (X/A, *)` induces an isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)`. -/
theorem isIso_map_quotientAdjunction_unit_app (n : ℤ) (X : CWPair.{u}) :
    IsIso ((E.E n).map (CWPair.quotientAdjunction.unit.app X).op) := by
  obtain ⟨W, _, _, S, K, hSK, i, r, e₁, e₂, h₁, h₂, h⟩ := CWPair.exists_excision_homotopyEquiv X
  have := E.isIso_map_excision n W S K hSK
  have := E.isIso_map_of_homotopyEquiv n r e₁ h₁ e₂ h₂
  rw [← h, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The natural isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)` induced by the collapse. -/
def quotientIso (n : ℤ) : (CWPair.quotient ⋙ CWPair.pointed).op ⋙ E.E n ≅ E.E n :=
  have := E.isIso_map_quotientAdjunction_unit_app n
  NatIso.ofComponents (fun X ↦ asIso ((E.E n).map (CWPair.quotientAdjunction.unit.app X.unop).op))
    fun f ↦ ((E.E n).map_comp _ _).symm.trans <|
      (congrArg (fun g ↦ (E.E n).map g.op)
        (CWPair.quotientAdjunction.unit.naturality f.unop).symm).trans
        ((E.E n).map_comp _ _)

@[simp]
lemma quotientIso_hom_app (n : ℤ) (X : CWPair.{u}ᵒᵖ) :
    (E.quotientIso n).hom.app X = (E.E n).map (CWPair.quotientAdjunction.unit.app X.unop).op :=
  (rfl)

end UnreducedCohomologyTheory

namespace UnreducedHomologyTheory

variable {C : Type*} [Category* C] [Abelian C] (E : UnreducedHomologyTheory.{u} C)

/-- **The five lemma for CW pairs.** A map of CW pairs `(X, A) ⟶ (Y, B)` which induces isomorphisms
of the absolute groups of `X` and `Y`, and of those of `A` and `B`, induces isomorphisms of the
relative groups. -/
theorem isIso_map_of_isIso_map_ambient_of_isIso_map_subspace {X Y : CWPair.{u}} (f : X ⟶ Y)
    (h₁ : ∀ n, IsIso ((E.E n).map (CWPair.ambient.map f)))
    (h₂ : ∀ n, IsIso ((E.E n).map (CWPair.subspace.map f))) (n : ℤ) : IsIso ((E.E n).map f) :=
  (isIso_op_iff _).1 (E.op.isIso_map_of_isIso_map_ambient_of_isIso_map_subspace f
    (fun k ↦ (isIso_op_iff _).2 (h₁ k)) (fun k ↦ (isIso_op_iff _).2 (h₂ k)) n)

/-- A map of CW pairs `(X, A) ⟶ (Y, B)` whose maps `X ⟶ Y` and `A ⟶ B` are homotopy equivalences
induces isomorphisms of relative groups. The homotopies need not be homotopies of pairs. -/
theorem isIso_map_of_homotopyEquiv (n : ℤ) {X Y : CWPair.{u}} (f : X ⟶ Y)
    (e₁ : X.obj.fst ≃ₕ Y.obj.fst) (h₁ : e₁.toFun = (TopPair.Hom.fst f.hom).hom)
    (e₂ : X.obj.snd ≃ₕ Y.obj.snd) (h₂ : e₂.toFun = (TopPair.Hom.snd f.hom).hom) :
    IsIso ((E.E n).map f) :=
  (isIso_op_iff _).1 (E.op.isIso_map_of_homotopyEquiv n f e₁ h₁ e₂ h₂)

/-- **The relative groups of a CW pair are the groups of its quotient.** The collapse
`(X, A) ⟶ (X/A, *)` induces an isomorphism `Eₙ(X, A) ≅ Eₙ(X/A, *)`. -/
theorem isIso_map_quotientAdjunction_unit_app (n : ℤ) (X : CWPair.{u}) :
    IsIso ((E.E n).map (CWPair.quotientAdjunction.unit.app X)) :=
  (isIso_op_iff _).1 (E.op.isIso_map_quotientAdjunction_unit_app n X)

/-- The natural isomorphism `Eₙ(X, A) ≅ Eₙ(X/A, *)` induced by the collapse. -/
def quotientIso (n : ℤ) : E.E n ≅ (CWPair.quotient ⋙ CWPair.pointed) ⋙ E.E n :=
  have := E.isIso_map_quotientAdjunction_unit_app n
  NatIso.ofComponents (fun X ↦ asIso ((E.E n).map (CWPair.quotientAdjunction.unit.app X)))
    fun f ↦ ((E.E n).map_comp _ _).symm.trans <|
      (congrArg (E.E n).map (CWPair.quotientAdjunction.unit.naturality f)).trans
        ((E.E n).map_comp _ _)

@[simp]
lemma quotientIso_hom_app (n : ℤ) (X : CWPair.{u}) :
    (E.quotientIso n).hom.app X = (E.E n).map (CWPair.quotientAdjunction.unit.app X) :=
  (rfl)

end UnreducedHomologyTheory

end TauCeti
