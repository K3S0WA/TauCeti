/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.CohomologyTheory
public import TauCeti.Topology.Category.TopTriple.CWTriple
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.Braid

/-!
# The exact sequence of a triple in unreduced cohomology

Let `E` be an unreduced cohomology theory on CW pairs and let `(X, A, B)` be a CW triple
(`TauCeti.CWTriple`). Its three pairs form the long exact sequence

`⋯ ⟶ Eⁿ(X, A) ⟶ Eⁿ(X, B) ⟶ Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A) ⟶ Eⁿ⁺¹(X, B) ⟶ ⋯`.

The first two maps are induced by the maps of pairs `(A, B) ⟶ (X, B) ⟶ (X, A)`. The connecting map
`TauCeti.UnreducedCohomologyTheory.tripleδ` is `Eⁿ(A, B) ⟶ Eⁿ(A)` followed by the connecting map
`Eⁿ(A) ⟶ Eⁿ⁺¹(X, A)` of the pair `(X, A)`, without a sign. It is natural in the triple, and maps of
theories commute with it (`TauCeti.UnreducedCohomologyTheory.Hom.tripleδ_comm`).

If the target category is abelian, the sequence is exact:
`TauCeti.UnreducedCohomologyTheory.exact_triple_total` at `Eⁿ(X, B)`,
`TauCeti.UnreducedCohomologyTheory.exact_triple_inner` at `Eⁿ(A, B)` and
`TauCeti.UnreducedCohomologyTheory.exact_triple_outer` at `Eⁿ⁺¹(X, A)`. This is the braid lemma for
the sequences of the three pairs. The same sequence for homology pretheories on all pairs of spaces
is `TopPair.HomologyPretheory.exact_triple_total` and its companions.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 10.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite ComposableArrows

namespace TauCeti.UnreducedCohomologyTheory

open CWPair CWTriple

variable {C : Type*} [Category* C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- The connecting map `Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A)` of a CW triple `(X, A, B)`: the map
`Eⁿ(A, B) ⟶ Eⁿ(A)` followed by the connecting map of the pair `(X, A)`. -/
def tripleδ : innerPair.op ⋙ E.E n ⟶ outerPair.op ⋙ E.E (n + 1) :=
  Functor.whiskerRight (NatTrans.op outerSubspaceToInner) (E.E n) ≫
    Functor.whiskerLeft outerPair.op (E.δ n)

lemma tripleδ_app (T : CWTriple.{u}ᵒᵖ) :
    (E.tripleδ n).app T = (E.E n).map (outerSubspaceToInner.app T.unop).op ≫
      (E.δ n).app (op (outerPair.obj T.unop)) := (rfl)

/-- A map of unreduced cohomology theories commutes with the connecting maps of triples. -/
@[reassoc]
lemma Hom.tripleδ_comm {E F : UnreducedCohomologyTheory.{u} C} (f : E ⟶ F) (n : ℤ)
    (T : CWTriple.{u}ᵒᵖ) :
    (E.tripleδ n).app T ≫ (f.hom (n + 1)).app (op (outerPair.obj T.unop)) =
      (f.hom n).app (op (innerPair.obj T.unop)) ≫ (F.tripleδ n).app T := by
  have h := (f.hom n).naturality (outerSubspaceToInner.app T.unop).op
  rw [tripleδ_app, tripleδ_app, Category.assoc, f.comm_app n (op (outerPair.obj T.unop)),
    ← reassoc_of% h]

/-! ### The braid of the three pairs

The squares of the braid formed by the sequences of the three pairs are the images of the equations
of morphisms of `TauCeti.CWTriple`. As there, the types use that the ambient space of `(A, B)` is
the subspace of `(X, A)` by definition, and similarly for the other pairs. -/

private lemma map_op_comp_map_op {P Q R : CWPair.{u}} {f : P ⟶ Q} {g : Q ⟶ R} {k : P ⟶ R}
    (h : f ≫ g = k) : (E.E n).map g.op ≫ (E.E n).map f.op = (E.E n).map k.op := by
  rw [← Functor.map_comp, ← op_comp, h]

variable (T : CWTriple.{u})

private lemma tripleδ_app_op : (E.tripleδ n).app (op T) =
    (E.E n).map (ambientπ.app (innerPair.obj T)).op ≫ (E.δ n).app (op (outerPair.obj T)) :=
  (E.tripleδ_app n (op T)).trans <| congrArg
    (fun f ↦ (E.E n).map (Quiver.Hom.op f) ≫ (E.δ n).app (op (outerPair.obj T)))
    (outerSubspaceToInner_app T)

private lemma map_totalToOuter_comp_map_ambientπ :
    (E.E n).map (totalToOuter.app T).op ≫ (E.E n).map (ambientπ.app (totalPair.obj T)).op =
      (E.E n).map (ambientπ.app (outerPair.obj T)).op :=
  E.map_op_comp_map_op n (ambientπ_comp_totalToOuter_app T)

private lemma map_innerToTotal_comp_map_ambientπ :
    (E.E n).map (innerToTotal.app T).op ≫ (E.E n).map (ambientπ.app (innerPair.obj T)).op =
      (E.E n).map (ambientπ.app (totalPair.obj T)).op ≫
        (E.E n).map (subspaceι.app (outerPair.obj T)).op :=
  (E.map_op_comp_map_op n (subspaceι_comp_ambientπ T).symm).trans (E.map_op_comp_map_op n rfl).symm

private lemma map_subspaceι_comp_map_subspaceι :
    (E.E n).map (subspaceι.app (outerPair.obj T)).op ≫
        (E.E n).map (subspaceι.app (innerPair.obj T)).op =
      (E.E n).map (subspaceι.app (totalPair.obj T)).op :=
  E.map_op_comp_map_op n (subspaceι_comp_subspaceι T)

private lemma δ_comp_map_innerToTotal :
    (E.δ n).app (op (totalPair.obj T)) ≫ (E.E (n + 1)).map (innerToTotal.app T).op =
      (E.δ n).app (op (innerPair.obj T)) := by
  have h : (E.E n).map (subspace.map (innerToTotal.app T)).op = 𝟙 _ :=
    (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f)) (subspace_map_innerToTotal_app T)).trans
      ((E.E n).map_id _)
  exact ((E.δ n).naturality (innerToTotal.app T).op).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.id_comp _))

private lemma δ_comp_map_totalToOuter :
    (E.δ n).app (op (outerPair.obj T)) ≫ (E.E (n + 1)).map (totalToOuter.app T).op =
      (E.E n).map (subspaceι.app (innerPair.obj T)).op ≫ (E.δ n).app (op (totalPair.obj T)) :=
  ((E.δ n).naturality (totalToOuter.app T).op).symm.trans <| congrArg
    (fun f ↦ (E.E n).map (Quiver.Hom.op f) ≫ (E.δ n).app (op (totalPair.obj T)))
    (subspace_map_totalToOuter_app T)

private lemma comp_comp_eq_zero_of_eq_right {P Q Q' R S : C} {f : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ S}
    {f' : P ⟶ Q'} {g' : Q' ⟶ R} (w : f ≫ g = f' ≫ g') (w' : g' ≫ h = 0) : f ≫ g ≫ h = 0 := by
  rw [reassoc_of% w, w', comp_zero]

private lemma comp_comp_eq_zero_of_eq_left {P Q R R' S : C} {f : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ S}
    {g' : Q ⟶ R'} {h' : R' ⟶ S} (w : g ≫ h = g' ≫ h') (w' : f ≫ g' = 0) :
    (f ≫ g) ≫ h = 0 := by
  rw [Category.assoc, w, reassoc_of% w', zero_comp]

/-- The maps `Eⁿ(X, B) ⟶ Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A)` of a CW triple compose to zero. -/
@[reassoc (attr := simp)]
lemma map_innerToTotal_comp_tripleδ :
    (E.E n).map (innerToTotal.app T).op ≫ (E.tripleδ n).app (op T) = 0 := by
  rw [tripleδ_app_op]
  exact comp_comp_eq_zero_of_eq_right (E.map_innerToTotal_comp_map_ambientπ n T)
    ((E.exact_subspace n (outerPair.obj T)).toIsComplex.zero 0)

/-- The maps `Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A) ⟶ Eⁿ⁺¹(X, B)` of a CW triple compose to zero. -/
@[reassoc (attr := simp)]
lemma tripleδ_comp_map_totalToOuter :
    (E.tripleδ n).app (op T) ≫ (E.E (n + 1)).map (totalToOuter.app T).op = 0 := by
  rw [tripleδ_app_op]
  exact comp_comp_eq_zero_of_eq_left (E.δ_comp_map_totalToOuter n T)
    ((E.exact_ambient n (innerPair.obj T)).toIsComplex.zero 0)

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- If the inclusion `A ⟶ X` of a CW pair is an isomorphism, then `Eⁿ(X, A) = 0`. -/
lemma isZero_obj_of_isIso_map (X : CWPair.{u}) [IsIso X.obj.map] :
    IsZero ((E.E n).obj (op X)) := by
  have : IsIso ((ObjectProperty.ι _).map (subspaceι.app X)) := by
    rw [ObjectProperty.ι_map, subspaceι_app_hom]
    exact inferInstanceAs (IsIso (TopPair.incl.map X.obj.map))
  have : IsIso (subspaceι.app X) := isIso_of_reflects_iso _ (ObjectProperty.ι _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  refine ((E.exact_pair m X).exact 0).isZero_X₂ ?_ ?_
  · exact zero_of_epi_comp ((E.E m).map (subspaceι.app X).op)
      ((E.exact_subspace m X).toIsComplex.zero 0)
  · exact zero_of_comp_mono ((E.E (m + 1)).map (subspaceι.app X).op)
      ((E.exact_ambient (m + 1) X).toIsComplex.zero 0)

/-- The maps `Eⁿ(X, A) ⟶ Eⁿ(X, B) ⟶ Eⁿ(A, B)` of a CW triple compose to zero: the composite factors
through `Eⁿ(A, A)`, which vanishes. -/
@[reassoc (attr := simp)]
lemma map_totalToOuter_comp_map_innerToTotal (T : CWTriple.{u}) :
    (E.E n).map (totalToOuter.app T).op ≫ (E.E n).map (innerToTotal.app T).op = 0 := by
  let D : CWPair.{u} := ⟨TopPair.diag.obj T.obj.snd,
    TopPair.isCWPair_diag (TopPair.isCWPair_ofTopCat_fst (innerPair.obj T).property)⟩
  -- The inclusion of the subspace of `(A, A)` is the identity of `A` by definition.
  have : IsIso D.obj.map := inferInstanceAs (IsIso (𝟙 T.obj.snd))
  let f : innerPair.obj T ⟶ D := ObjectProperty.homMk (TopPair.ofHom (𝟙 T.obj.snd) T.obj.innerMap)
  let g : D ⟶ outerPair.obj T := ObjectProperty.homMk (TopPair.ofHom T.obj.outerMap (𝟙 T.obj.snd))
  have h : innerToTotal.app T ≫ totalToOuter.app T = f ≫ g :=
    ObjectProperty.hom_ext _ <| (congrArg₂ (· ≫ ·) (innerToTotal_app_hom T)
      (totalToOuter_app_hom T)).trans <| TopPair.hom_ext_of_fst _ <|
        (Category.comp_id _).trans (Category.id_comp _).symm
  rw [E.map_op_comp_map_op n h, op_comp, Functor.map_comp,
    (E.isZero_obj_of_isIso_map n D).eq_of_tgt ((E.E n).map g.op) 0, zero_comp]

end Preadditive

section Abelian

variable [Abelian C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ) (T : CWTriple.{u})

/-- **Exactness of the sequence of a triple** at `Eⁿ(X, B)`: the sequence
`Eⁿ(X, A) ⟶ Eⁿ(X, B) ⟶ Eⁿ(A, B)` is exact. -/
theorem exact_triple_total :
    (mk₂ ((E.E n).map (totalToOuter.app T).op) ((E.E n).map (innerToTotal.app T).op)).Exact := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  exact Abelian.exact_of_braid (E.map_totalToOuter_comp_map_innerToTotal _ T)
    (E.δ_comp_map_totalToOuter m T) (E.δ_comp_map_innerToTotal m T)
    (E.map_totalToOuter_comp_map_ambientπ _ T)
    (E.map_innerToTotal_comp_map_ambientπ _ T)
    (E.exact_ambient _ (outerPair.obj T)) (E.exact_pair m (totalPair.obj T))
    (E.exact_subspace m (innerPair.obj T))

/-- **Exactness of the sequence of a triple** at `Eⁿ(A, B)`: the sequence
`Eⁿ(X, B) ⟶ Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A)` is exact. -/
theorem exact_triple_inner :
    (mk₂ ((E.E n).map (innerToTotal.app T).op) ((E.tripleδ n).app (op T))).Exact := by
  rw [tripleδ_app_op]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  exact Abelian.exact_comp_right_of_braid (E.δ_comp_map_innerToTotal m T)
    (E.map_innerToTotal_comp_map_ambientπ _ T)
    (E.map_subspaceι_comp_map_subspaceι _ T)
    ((E.exact_ambient _ (innerPair.obj T)).toIsComplex.zero 0)
    (E.exact_subspace _ (outerPair.obj T)) (E.exact_ambient _ (totalPair.obj T))
    (E.exact_pair m (innerPair.obj T))

/-- **Exactness of the sequence of a triple** at `Eⁿ⁺¹(X, A)`: the sequence
`Eⁿ(A, B) ⟶ Eⁿ⁺¹(X, A) ⟶ Eⁿ⁺¹(X, B)` is exact. -/
theorem exact_triple_outer :
    (mk₂ ((E.tripleδ n).app (op T)) ((E.E (n + 1)).map (totalToOuter.app T).op)).Exact := by
  rw [tripleδ_app_op]
  exact Abelian.exact_comp_left_of_braid (E.map_totalToOuter_comp_map_ambientπ _ T)
    (E.δ_comp_map_totalToOuter n T) (E.map_subspaceι_comp_map_subspaceι n T)
    ((E.exact_subspace n (outerPair.obj T)).toIsComplex.zero 0)
    (E.exact_ambient n (innerPair.obj T)) (E.exact_subspace n (totalPair.obj T))
    (E.exact_pair n (outerPair.obj T))

end Abelian

end TauCeti.UnreducedCohomologyTheory
