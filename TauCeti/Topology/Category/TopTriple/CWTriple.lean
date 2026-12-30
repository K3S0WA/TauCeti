/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair.CWPair
public import TauCeti.Topology.Category.TopTriple

/-!
# Triples of CW complexes

A triple `B ⊆ A ⊆ X` of spaces is a **CW triple** (`TauCeti.TopTriple.isCWTriple`) if the three
pairs `(A, B)`, `(X, B)` and `(X, A)` are CW pairs. Nested subcomplexes of a CW complex form a CW
triple (`TauCeti.CWTriple.ofSubcomplex`). The three CW structures need not be related. This is all
that the exact sequence of a triple uses.

The three pairs are functors on the category `TauCeti.CWTriple` of CW triples, with the maps
of pairs `(A, B) ⟶ (X, B) ⟶ (X, A)` (`TauCeti.CWTriple.innerToTotal`,
`TauCeti.CWTriple.totalToOuter`) and `(A, ∅) ⟶ (A, B)` (`TauCeti.CWTriple.outerSubspaceToInner`).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology

/-- The pair `(X, X)` of a CW complex is a CW pair. -/
lemma TopPair.isCWPair_diag {X : TopCat.{u}} (h : isCWPair (TopPair.ofTopCat X)) :
    isCWPair (TopPair.diag.obj X) := by
  obtain ⟨(_ : T2Space X), (_ : CWComplex (univ : Set X)), -⟩ := (isCWPair_iff _).1 h
  exact (isCWPair_iff _).2 ⟨‹_›, ‹_›, (⊤ : CWComplex.Subcomplex (univ : Set X)),
    (RelCWComplex.Subcomplex.coe_top (X := X)).trans range_id.symm⟩

namespace TauCeti

open TopPair

/-- A triple `B ⊆ A ⊆ X` of spaces is a **CW triple** if `(A, B)`, `(X, B)` and `(X, A)` are CW
pairs. -/
def TopTriple.isCWTriple : ObjectProperty TopTriple.{u} := fun T ↦
  isCWPair (innerPair.obj T) ∧ isCWPair (totalPair.obj T) ∧ isCWPair (outerPair.obj T)

lemma TopTriple.isCWTriple_iff (T : TopTriple.{u}) : isCWTriple T ↔
    isCWPair (innerPair.obj T) ∧ isCWPair (totalPair.obj T) ∧ isCWPair (outerPair.obj T) :=
  Iff.rfl

/-- The category of **CW triples** and all continuous maps of triples. -/
abbrev CWTriple : Type (u + 1) := TopTriple.isCWTriple.{u}.FullSubcategory

namespace CWTriple

/-- The CW triple `(X, A, B)` of nested subcomplexes `B ⊆ A` of a Hausdorff CW complex `X`. -/
abbrev ofSubcomplex (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]
    {A B : CWComplex.Subcomplex (univ : Set X)} (h : (B : Set X) ⊆ A) : CWTriple.{u} :=
  ⟨TopTriple.ofSubset h, (TopTriple.isCWTriple_iff _).2 ⟨isCWPair_ofInclusion h,
    isCWPair.prop_of_iso (TopTriple.ofSubsetTotalPairIso h).symm (isCWPair_ofSubset X B),
    isCWPair_ofSubset X A⟩⟩

/-! ### The three pairs

The bodies of the three functors are exposed: the types of the maps between them use their values on
objects. -/

/-- The CW pair `(A, B)` of a CW triple `(X, A, B)`. -/
@[expose] def innerPair : CWTriple.{u} ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopTriple.innerPair) fun T ↦
    ((TopTriple.isCWTriple_iff _).1 T.property).1

/-- The CW pair `(X, B)` of a CW triple `(X, A, B)`. -/
@[expose] def totalPair : CWTriple.{u} ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopTriple.totalPair) fun T ↦
    ((TopTriple.isCWTriple_iff _).1 T.property).2.1

/-- The CW pair `(X, A)` of a CW triple `(X, A, B)`. -/
@[expose] def outerPair : CWTriple.{u} ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopTriple.outerPair) fun T ↦
    ((TopTriple.isCWTriple_iff _).1 T.property).2.2

@[simp]
lemma innerPair_obj_obj (T : CWTriple.{u}) :
    (innerPair.obj T).obj = TopTriple.innerPair.obj T.obj := rfl

@[simp]
lemma innerPair_map_hom {T T' : CWTriple.{u}} (φ : T ⟶ T') :
    (innerPair.map φ).hom = TopTriple.innerPair.map φ.hom := rfl

@[simp]
lemma totalPair_obj_obj (T : CWTriple.{u}) :
    (totalPair.obj T).obj = TopTriple.totalPair.obj T.obj := rfl

@[simp]
lemma totalPair_map_hom {T T' : CWTriple.{u}} (φ : T ⟶ T') :
    (totalPair.map φ).hom = TopTriple.totalPair.map φ.hom := rfl

@[simp]
lemma outerPair_obj_obj (T : CWTriple.{u}) :
    (outerPair.obj T).obj = TopTriple.outerPair.obj T.obj := rfl

@[simp]
lemma outerPair_map_hom {T T' : CWTriple.{u}} (φ : T ⟶ T') :
    (outerPair.map φ).hom = TopTriple.outerPair.map φ.hom := rfl

/-- The map of CW pairs `(A, B) ⟶ (X, B)` of a CW triple `(X, A, B)`. -/
def innerToTotal : innerPair.{u} ⟶ totalPair where
  app T := ObjectProperty.homMk (TopTriple.innerToTotal.app T.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ (TopTriple.innerToTotal.naturality φ.hom)

@[simp]
lemma innerToTotal_app_hom (T : CWTriple.{u}) :
    (innerToTotal.app T).hom = TopTriple.innerToTotal.app T.obj := (rfl)

/-- The map of CW pairs `(X, B) ⟶ (X, A)` of a CW triple `(X, A, B)`. -/
def totalToOuter : totalPair.{u} ⟶ outerPair where
  app T := ObjectProperty.homMk (TopTriple.totalToOuter.app T.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ (TopTriple.totalToOuter.naturality φ.hom)

@[simp]
lemma totalToOuter_app_hom (T : CWTriple.{u}) :
    (totalToOuter.app T).hom = TopTriple.totalToOuter.app T.obj := (rfl)

/-- The map of CW pairs `(A, ∅) ⟶ (A, B)` of a CW triple `(X, A, B)`, with the space `A` as the
subspace of the pair `(X, A)`. It is `CWPair.ambientπ` for the pair `(A, B)`, whose ambient space is
the subspace of `(X, A)` by definition. -/
def outerSubspaceToInner : outerPair.{u} ⋙ CWPair.subspace ⟶ innerPair where
  app T := CWPair.ambientπ.app (innerPair.obj T)
  naturality _ _ φ := CWPair.ambientπ.naturality (innerPair.map φ)

lemma outerSubspaceToInner_app (T : CWTriple.{u}) :
    outerSubspaceToInner.app T = CWPair.ambientπ.app (innerPair.obj T) := (rfl)

/-! ### Commutative squares

The pairs `(X, B)` and `(X, A)` have the same ambient space, `(A, B)` and `(X, B)` the same
subspace, and the ambient space of `(A, B)` is the subspace of `(X, A)`. These equalities hold by
definition, and the following equations of morphisms use them. -/

section Squares

variable (T : CWTriple.{u})

/-- The maps of pairs `(X, ∅) ⟶ (X, B) ⟶ (X, A)` compose to `(X, ∅) ⟶ (X, A)`. -/
lemma ambientπ_comp_totalToOuter_app :
    CWPair.ambientπ.app (totalPair.obj T) ≫ totalToOuter.app T =
      CWPair.ambientπ.app (outerPair.obj T) := by
  refine ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ ?_)
  rw [ObjectProperty.FullSubcategory.comp_hom, CWPair.ambientπ_app_hom, CWPair.ambientπ_app_hom,
    totalToOuter_app_hom]
  rfl

/-- The two maps of pairs `(A, ∅) ⟶ (X, B)` through `(X, ∅)` and through `(A, B)` agree. -/
lemma subspaceι_comp_ambientπ :
    CWPair.subspaceι.app (outerPair.obj T) ≫ CWPair.ambientπ.app (totalPair.obj T) =
      CWPair.ambientπ.app (innerPair.obj T) ≫ innerToTotal.app T := by
  -- Both maps are the inclusion `A ⟶ X` on ambient spaces.
  have h₁ := congrArg₂ (· ≫ ·) (CWPair.subspaceι_app_hom (outerPair.obj T))
    (CWPair.ambientπ_app_hom (totalPair.obj T))
  have h₂ := congrArg₂ (· ≫ ·) (CWPair.ambientπ_app_hom (innerPair.obj T)) (innerToTotal_app_hom T)
  refine ObjectProperty.hom_ext _ (h₁.trans (.trans ?_ h₂.symm))
  exact TopPair.hom_ext_of_fst _ rfl

/-- The inclusions `B ⟶ A ⟶ X` compose to `B ⟶ X`. -/
lemma subspaceι_comp_subspaceι :
    CWPair.subspaceι.app (innerPair.obj T) ≫ CWPair.subspaceι.app (outerPair.obj T) =
      CWPair.subspaceι.app (totalPair.obj T) := by
  have h := congrArg₂ (· ≫ ·) (CWPair.subspaceι_app_hom (innerPair.obj T))
    (CWPair.subspaceι_app_hom (outerPair.obj T))
  refine ObjectProperty.hom_ext _ <|
    h.trans (.trans ?_ (CWPair.subspaceι_app_hom (totalPair.obj T)).symm)
  exact (incl.map_comp _ _).symm.trans (congrArg incl.map T.obj.innerMap_comp_outerMap)

/-- On subspaces `(A, B) ⟶ (X, B)` is the identity of `B`. -/
lemma subspace_map_innerToTotal_app :
    CWPair.subspace.map (innerToTotal.app T) = 𝟙 (CWPair.subspace.obj (innerPair.obj T)) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [CWPair.subspace_map_hom, innerToTotal_app_hom, TopTriple.innerToTotal_app_snd]
  exact incl.map_id _

/-- On subspaces `(X, B) ⟶ (X, A)` is the inclusion of `B` in `A`. -/
lemma subspace_map_totalToOuter_app :
    CWPair.subspace.map (totalToOuter.app T) = CWPair.subspaceι.app (innerPair.obj T) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [CWPair.subspace_map_hom, totalToOuter_app_hom, TopTriple.totalToOuter_app_snd,
    CWPair.subspaceι_app_hom]
  rfl

end Squares

end CWTriple

end TauCeti
