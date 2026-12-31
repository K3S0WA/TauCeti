/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.CohomologyTheory
import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.Triple
import TauCeti.CategoryTheory.Abelian.CommSq.Ladder

/-!
# The Mayer–Vietoris sequence of two subcomplexes

Let `X` be a Hausdorff CW complex which is the union of two subcomplexes `A` and `B`, in this order,
and let `E` be an unreduced cohomology theory with values in an abelian category. The sequence
`Eⁿ(X) ⟶ Eⁿ(A) ⊞ Eⁿ(B) ⟶ Eⁿ(A ∩ B) ⟶ Eⁿ⁺¹(X) ⟶ Eⁿ⁺¹(A) ⊞ Eⁿ⁺¹(B)` is exact
(`TauCeti.UnreducedCohomologyTheory.exact_mayerVietoris`).

The first map is (restriction, restriction) and the second is `(a, b) ↦ a| - b|`. The connecting map
is `Eⁿ(A ∩ B) ⟶ Eⁿ⁺¹(A, A ∩ B) ≅ Eⁿ⁺¹(X, B) ⟶ Eⁿ⁺¹(X)`, with the connecting map of the pair of the
first subcomplex and no sign (`TauCeti.UnreducedCohomologyTheory.mayerVietorisδ`). Exchanging `A`
and `B` changes the sign (`TauCeti.UnreducedCohomologyTheory.mayerVietorisδ_swap`). The connecting
map is natural in the triad `(X; A, B)` and in the theory.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  Chapter 19, Section 3, p. 147 (for a cover by the interiors of two subspaces).
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, Chapter I, Section 15 (the exact sequence of a triad and its signs).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

namespace CWPair

variable {X Y : TopCat.{u}} [T2Space X] [CWComplex (univ : Set X)]
  [T2Space Y] [CWComplex (univ : Set Y)]

/-- A subcomplex `A` of a CW complex, as the CW pair `(A, ∅)`. -/
abbrev subcomplex (A : CWComplex.Subcomplex (univ : Set X)) : CWPair.{u} :=
  subspace.obj (ofSubcomplex X A)

/-- The inclusion of a subcomplex in the CW complex. -/
abbrev subcomplexι (A : CWComplex.Subcomplex (univ : Set X)) : subcomplex A ⟶ absolute X :=
  subspaceι.app (ofSubcomplex X A)

/-- The inclusion of nested subcomplexes. -/
abbrev subcomplexOfLE {A B : CWComplex.Subcomplex (univ : Set X)} (h : (A : Set X) ⊆ B) :
    subcomplex A ⟶ subcomplex B :=
  subspaceι.app (ofLE h)

/-- The map of CW pairs `(A, ∅) ⟶ (A', ∅)` of subcomplexes given by a continuous map
`f : X ⟶ Y` with `f(A) ⊆ A'`. -/
abbrev subcomplexMap (f : X ⟶ Y) {A : CWComplex.Subcomplex (univ : Set X)}
    {A' : CWComplex.Subcomplex (univ : Set Y)} (hf : MapsTo f (A : Set X) A') :
    subcomplex A ⟶ subcomplex A' :=
  subspace.map (X := ofSubcomplex X A) (Y := ofSubcomplex Y A')
    (ObjectProperty.homMk (TopPair.ofSubsetMap f hf))

/-- The map of CW pairs `(X, ∅) ⟶ (Y, ∅)` of a continuous map. -/
abbrev absoluteMap (f : X ⟶ Y) : absolute X ⟶ absolute Y :=
  ObjectProperty.homMk (TopPair.incl.map f)

private lemma fst_excision (A B : CWComplex.Subcomplex (univ : Set X)) :
    TopPair.Hom.fst (excision A B).hom = TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ := by
  ext x
  exact excision_hom_fst_apply A B x

/-- On ambient spaces the excision map is the inclusion of the first subcomplex. -/
lemma ambient_map_excision (A B : CWComplex.Subcomplex (univ : Set X)) :
    ambient.map (excision A B) = subcomplexι A :=
  ObjectProperty.hom_ext _ ((congrArg TopPair.incl.map (fst_excision A B)).trans
    (subspaceι_app_hom (ofSubcomplex X A)).symm)

/-- On subspaces the excision map is the inclusion of the intersection in the second subcomplex. -/
lemma subspace_map_excision (A B : CWComplex.Subcomplex (univ : Set X)) :
    subspace.map (excision A B) = subcomplexOfLE (A := A ⊓ B) (B := B) inter_subset_right := by
  refine ObjectProperty.hom_ext _ ((congrArg TopPair.incl.map (excision_hom_snd A B)).trans ?_)
  exact (subspaceι_app_hom (ofLE (A := A ⊓ B) (B := B) inter_subset_right)).symm

private lemma fst_innerToTotal {A B : CWComplex.Subcomplex (univ : Set X)} (h : (B : Set X) ⊆ A) :
    TopPair.Hom.fst (CWTriple.innerToTotal.app (.ofSubcomplex X h)).hom =
      TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :=
  (congrArg _ (CWTriple.innerToTotal_app_hom _)).trans (TopTriple.innerToTotal_app_fst)

private lemma fst_totalToOuter {A B : CWComplex.Subcomplex (univ : Set X)} (h : (B : Set X) ⊆ A) :
    TopPair.Hom.fst (CWTriple.totalToOuter.app (.ofSubcomplex X h)).hom = 𝟙 X :=
  (congrArg _ (CWTriple.totalToOuter_app_hom _)).trans (TopTriple.totalToOuter_app_fst)

end CWPair

namespace UnreducedCohomologyTheory

open CWPair

section Helpers

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C)
  (n : ℤ)

/-- Maps of CW pairs agree when their maps of ambient spaces do. -/
private lemma map_comp_eq {P Q R : CWPair.{u}} {f : P ⟶ Q} {g : Q ⟶ R} {k : P ⟶ R}
    (h : TopPair.Hom.fst f.hom ≫ TopPair.Hom.fst g.hom = TopPair.Hom.fst k.hom) :
    (E.E n).map g.op ≫ (E.E n).map f.op = (E.E n).map k.op := by
  rw [← Functor.map_comp, ← op_comp,
    ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ h : (f ≫ g).hom = k.hom)]

private lemma map_ambientπ_comp {P Q : CWPair.{u}} (f : P ⟶ Q) :
    (E.E n).map f.op ≫ (E.E n).map (ambientπ.app P).op =
      (E.E n).map (ambientπ.app Q).op ≫ (E.E n).map (ambient.map f).op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ambientπ.naturality,
    Functor.id_map]

private lemma map_subspaceι_comp {P Q : CWPair.{u}} (f : P ⟶ Q) :
    (E.E n).map (ambient.map f).op ≫ (E.E n).map (subspaceι.app P).op =
      (E.E n).map (subspaceι.app Q).op ≫ (E.E n).map (subspace.map f).op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, subspaceι.naturality]

/-- The connecting maps of `(X, B)` and `(A, B)` for nested subcomplexes `B ⊆ A`. -/
private lemma δ_comp_map_innerToTotal {X : TopCat.{u}} [T2Space X] [CWComplex (univ : Set X)]
    {A B : CWComplex.Subcomplex (univ : Set X)} (h : (B : Set X) ⊆ A) :
    (E.δ n).app (op (ofSubcomplex X B)) ≫
        (E.E (n + 1)).map (CWTriple.innerToTotal.app (.ofSubcomplex X h)).op =
      (E.δ n).app (op (ofLE h)) :=
  ((E.δ n).naturality (CWTriple.innerToTotal.app (.ofSubcomplex X h)).op).symm.trans <|
    (congrArg (· ≫ _) <| (congrArg (fun g ↦ (E.E n).map (Quiver.Hom.op g))
      (CWTriple.subspace_map_innerToTotal_app _)).trans ((E.E n).map_id _)).trans
        (Category.id_comp _)

end Helpers

variable {C : Type*} [Category* C] [Abelian C] (E : UnreducedCohomologyTheory.{u} C)
  {X : TopCat.{u}} [T2Space X] [CWComplex (univ : Set X)]
  (A B : CWComplex.Subcomplex (univ : Set X))

/-- The map `Eⁿ(X) ⟶ Eⁿ(A) ⊞ Eⁿ(B)` with both components the restriction. -/
abbrev mayerVietorisRestrict (n : ℤ) :
    (E.E n).obj (op (absolute X)) ⟶
      (E.E n).obj (op (subcomplex A)) ⊞ (E.E n).obj (op (subcomplex B)) :=
  biprod.lift ((E.E n).map (subcomplexι A).op) ((E.E n).map (subcomplexι B).op)

/-- The map `(restriction, −restriction) : Eⁿ(A) ⊞ Eⁿ(B) ⟶ Eⁿ(A ∩ B)`. -/
abbrev mayerVietorisDiff (n : ℤ) :
    (E.E n).obj (op (subcomplex A)) ⊞ (E.E n).obj (op (subcomplex B)) ⟶
      (E.E n).obj (op (subcomplex (A ⊓ B))) :=
  biprod.desc ((E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := A) inter_subset_left).op)
    (-(E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := B) inter_subset_right).op)

variable (h : (A : Set X) ∪ B = univ)

/-- The **Mayer–Vietoris connecting map** `Eⁿ(A ∩ B) ⟶ Eⁿ⁺¹(X)` of a CW complex `X = A ∪ B`: the
connecting map `Eⁿ(A ∩ B) ⟶ Eⁿ⁺¹(A, A ∩ B)`, the inverse of the excision isomorphism
`Eⁿ⁺¹(X, B) ≅ Eⁿ⁺¹(A, A ∩ B)`, and the map to `Eⁿ⁺¹(X)`. It depends on the order of `A` and `B`. -/
def mayerVietorisδ (n : ℤ) :
    (E.E n).obj (op (subcomplex (A ⊓ B))) ⟶ (E.E (n + 1)).obj (op (absolute X)) :=
  haveI := E.isIso_map_excision (n + 1) X A B h
  (E.δ n).app (op (ofLE (A := A ⊓ B) (B := A) inter_subset_left)) ≫
    inv ((E.E (n + 1)).map (excision A B).op) ≫
      (E.E (n + 1)).map (ambientπ.app (ofSubcomplex X B)).op

/-- The connecting map as a composite, for any instance of the excision isomorphism. -/
lemma mayerVietorisδ_eq (n : ℤ) [IsIso ((E.E (n + 1)).map (excision A B).op)] :
    E.mayerVietorisδ A B h n =
      (E.δ n).app (op (ofLE (A := A ⊓ B) (B := A) inter_subset_left)) ≫
        inv ((E.E (n + 1)).map (excision A B).op) ≫
          (E.E (n + 1)).map (ambientπ.app (ofSubcomplex X B)).op := (rfl)

/-- **The Mayer–Vietoris sequence.** For a Hausdorff CW complex `X = A ∪ B`, the sequence
`Eⁿ(X) → Eⁿ(A) ⊞ Eⁿ(B) → Eⁿ(A ∩ B) → Eⁿ⁺¹(X) → Eⁿ⁺¹(A) ⊞ Eⁿ⁺¹(B)`, with second map
`(restriction, −restriction)`, is exact at its three middle terms, for every integer `n`. -/
theorem exact_mayerVietoris (n : ℤ) :
    (ComposableArrows.mk₄ (E.mayerVietorisRestrict A B n) (E.mayerVietorisDiff A B n)
      (E.mayerVietorisδ A B h n) (E.mayerVietorisRestrict A B (n + 1))).Exact := by
  have := E.isIso_map_excision n X A B h
  have := E.isIso_map_excision (n + 1) X A B h
  have ha' := ambient_map_excision A B
  have hs := subspace_map_excision A B
  have ha (m : ℤ) := ha' ▸ E.map_ambientπ_comp m (excision A B)
  exact CategoryTheory.Abelian.exact_mk₄_of_ladder (E.exact_ambient n (ofSubcomplex X B))
    (E.exact_subspace n (ofSubcomplex X B)) (E.exact_pair n (ofSubcomplex X B))
    (E.exact_ambient (n + 1) (ofSubcomplex X B))
    (E.exact_ambient n (ofLE (A := A ⊓ B) (B := A) inter_subset_left))
    (E.exact_subspace n (ofLE (A := A ⊓ B) (B := A) inter_subset_left))
    (E.exact_pair n (ofLE (A := A ⊓ B) (B := A) inter_subset_left))
    (ha n) (hs ▸ ha' ▸ E.map_subspaceι_comp n (excision A B))
    (hs ▸ (E.δ n).naturality (excision A B).op) (ha (n + 1))

/-- **The swap rule.** Exchanging the two subcomplexes changes the sign of the Mayer–Vietoris
connecting map. The first map identifies `Eⁿ(B ∩ A)` with `Eⁿ(A ∩ B)`. -/
theorem mayerVietorisδ_swap (h' : (B : Set X) ∪ A = univ) (n : ℤ) :
    (E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := B ⊓ A) (inter_comm (A : Set X) B).subset).op ≫
        E.mayerVietorisδ A B h n =
      -E.mayerVietorisδ B A h' n := by
  let Q : CWPair.{u} := ofSubcomplex X (A ⊓ B)
  let TA : CWTriple.{u} := .ofSubcomplex X (A := A) (B := A ⊓ B) inter_subset_left
  let TB : CWTriple.{u} := .ofSubcomplex X (A := B) (B := A ⊓ B) inter_subset_right
  let tA : ofLE (A := A ⊓ B) (B := A) inter_subset_left ⟶ Q := CWTriple.innerToTotal.app TA
  let tB : ofLE (A := B ⊓ A) (B := B) inter_subset_left ⟶ Q :=
    ObjectProperty.homMk <| TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.symm⟩, by fun_prop⟩)
  let pA : Q ⟶ ofSubcomplex X A := CWTriple.totalToOuter.app TA
  let pB : Q ⟶ ofSubcomplex X B := CWTriple.totalToOuter.app TB
  have hA : (E.E (n + 1)).map pB.op ≫ (E.E (n + 1)).map tA.op =
      (E.E (n + 1)).map (excision A B).op := E.map_comp_eq _ <|
    (congrArg₂ (· ≫ ·) (fst_innerToTotal _) (fst_totalToOuter _)).trans (fst_excision A B).symm
  have hB : (E.E (n + 1)).map pA.op ≫ (E.E (n + 1)).map tB.op =
      (E.E (n + 1)).map (excision B A).op := E.map_comp_eq _ <|
    (congrArg (_ ≫ ·) (fst_totalToOuter _)).trans (fst_excision B A).symm
  have := E.isIso_map_excision (n + 1) X A B h
  have := E.isIso_map_excision (n + 1) X B A h'
  have he : (ComposableArrows.mk₂ ((E.E (n + 1)).map pA.op) ((E.E (n + 1)).map tA.op)).Exact :=
    E.exact_triple_total (n + 1) TA
  have h₀ : (E.E (n + 1)).map pB.op ≫ (E.E (n + 1)).map tB.op = 0 := by
    let q : ofLE (A := B ⊓ A) (B := B) inter_subset_left ⟶
        ofLE (A := A ⊓ B) (B := B) inter_subset_right := ObjectProperty.homMk <|
      TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.symm⟩, by fun_prop⟩)
    have hq : (E.E (n + 1)).map (CWTriple.innerToTotal.app TB).op ≫ (E.E (n + 1)).map q.op =
        (E.E (n + 1)).map tB.op := E.map_comp_eq _
          (congrArg (TopPair.Hom.fst q.hom ≫ ·) (fst_innerToTotal _))
    rw [← hq]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (E.map_totalToOuter_comp_map_innerToTotal (n + 1) TB)).trans zero_comp)
  have hc : (E.E n).map
      (subcomplexOfLE (A := A ⊓ B) (B := B ⊓ A) (inter_comm (A : Set X) B).subset).op ≫
        (E.E n).map (subspace.map tB).op = 𝟙 _ :=
    (E.map_comp_eq n (k := 𝟙 _) (congrArg (TopPair.Hom.fst (subspace.map tB).hom ≫ ·)
      (congrArg TopPair.Hom.fst (subspaceι_app_hom (ofLE _))))).trans ((E.E n).map_id _)
  have hex := CategoryTheory.Abelian.hexagon h₀ he ((E.exact_pair n Q).toIsComplex.zero 0) hA hB
    (E.δ_comp_map_innerToTotal n inter_subset_left)
    ((E.δ n).naturality tB.op).symm (E.map_comp_eq _ (k := ambientπ.app (ofSubcomplex X A))
      (congrArg (fun g ↦ TopPair.Hom.fst g.hom) (CWTriple.ambientπ_comp_totalToOuter_app TA)))
    (E.map_comp_eq _ (k := ambientπ.app (ofSubcomplex X B))
      (congrArg (fun g ↦ TopPair.Hom.fst g.hom) (CWTriple.ambientπ_comp_totalToOuter_app TB)))
  exact (congrArg (_ ≫ ·) hex).trans <| (Preadditive.comp_neg _ _).trans <| congrArg (-·) <|
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
      ((reassoc_of% hc) _).trans (Category.id_comp _)

/-- **Naturality of the Mayer–Vietoris connecting map** for a continuous map `f : X → Y` carrying
`A` into `A'` and `B` into `B'`. -/
@[reassoc]
theorem mayerVietorisδ_naturality {Y : TopCat.{u}} [T2Space Y] [CWComplex (univ : Set Y)]
    (A' B' : CWComplex.Subcomplex (univ : Set Y)) (h' : (A' : Set Y) ∪ B' = univ) (f : X ⟶ Y)
    (hA : MapsTo f (A : Set X) A') (hB : MapsTo f (B : Set X) B') (n : ℤ) :
    E.mayerVietorisδ A' B' h' n ≫ (E.E (n + 1)).map (absoluteMap f).op =
      (E.E n).map (subcomplexMap f (A := A ⊓ B) (A' := A' ⊓ B') (hA.inter_inter hB)).op ≫
        E.mayerVietorisδ A B h n := by
  have := E.isIso_map_excision (n + 1) X A B h
  have := E.isIso_map_excision (n + 1) Y A' B' h'
  let gB : ofSubcomplex X B ⟶ ofSubcomplex Y B' := ObjectProperty.homMk <|
    TopPair.ofHom f (TopCat.ofHom ⟨hB.restrict, f.hom.continuous.restrict hB⟩)
  let gA : ofLE (A := A ⊓ B) (B := A) inter_subset_left ⟶
      ofLE (A := A' ⊓ B') (B := A') inter_subset_left := ObjectProperty.homMk <|
    TopPair.ofHom (TopCat.ofHom ⟨hA.restrict, f.hom.continuous.restrict hA⟩)
      (TopCat.ofHom ⟨(hA.inter_inter hB).restrict, f.hom.continuous.restrict (hA.inter_inter hB)⟩)
  have h₁ : inv ((E.E (n + 1)).map (excision A' B').op) ≫ (E.E (n + 1)).map gB.op =
      (E.E (n + 1)).map gA.op ≫ inv ((E.E (n + 1)).map (excision A B).op) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    -- The left side is a composite of maps of ambient spaces by definition.
    exact (E.map_comp_eq _ (f := excision A B) (g := gB) (k := excision A B ≫ gB) rfl).trans
      (E.map_comp_eq _ (f := gA) (g := excision A' B') <|
        (congrArg (_ ≫ ·) (fst_excision A' B')).trans
          (congrArg (· ≫ _) (fst_excision A B)).symm).symm
  have h₂ := E.map_ambientπ_comp (n + 1) gB
  have h₃ := (E.δ n).naturality gA.op
  have h₄ : subspace.map gA = subcomplexMap f (A := A ⊓ B) (A' := A' ⊓ B') (hA.inter_inter hB) := by
    refine ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ ?_)
    ext x
    exact Subtype.ext (TopPair.ofSubsetMap_snd_apply f (hA.inter_inter hB) x).symm
  rw [← h₄]
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
    (congrArg (_ ≫ _ ≫ ·) h₂.symm).trans <| (congrArg (_ ≫ ·) ((reassoc_of% h₁) _)).trans <|
    ((reassoc_of% h₃) _).symm

/-- A morphism of theories commutes with the Mayer–Vietoris connecting maps. -/
@[reassoc]
theorem Hom.mayerVietorisδ_comm {E F : UnreducedCohomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ) :
    E.mayerVietorisδ A B h n ≫ (φ.hom (n + 1)).app (op (absolute X)) =
      (φ.hom n).app (op (subcomplex (A ⊓ B))) ≫ F.mayerVietorisδ A B h n := by
  have := E.isIso_map_excision (n + 1) X A B h
  have := F.isIso_map_excision (n + 1) X A B h
  have h₁ : inv ((E.E (n + 1)).map (excision A B).op) ≫
      (φ.hom (n + 1)).app (op (ofSubcomplex X B)) =
        (φ.hom (n + 1)).app _ ≫ inv ((F.E (n + 1)).map (excision A B).op) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, NatTrans.naturality]
  have h₂ := (φ.hom (n + 1)).naturality (ambientπ.app (ofSubcomplex X B)).op
  have h₃ := φ.comm_app n (op (ofLE (A := A ⊓ B) (B := A) inter_subset_left))
  exact (Category.assoc _ _ _).trans <| (congrArg _ ((Category.assoc _ _ _).trans <|
    (congrArg _ h₂).trans <| (reassoc_of% h₁) _)).trans <| (reassoc_of% h₃) _

end UnreducedCohomologyTheory

end TauCeti
