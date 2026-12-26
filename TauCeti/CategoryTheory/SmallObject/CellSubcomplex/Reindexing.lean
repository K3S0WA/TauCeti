/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex

/-!
# Reindexing selected-cell attachments and cutoffs

A cell attachment is packaged over an arbitrary arrow in the index category. Reindexing the two
endpoint indices therefore transports the subdiagram pushout and the original pushout together.
The cutoff construction uses this operation once at each selected cell; it does not transport
individual morphisms by heterogeneous equality.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe w₁ w₂ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}

/-- A generator and its two compatible pushout squares over one arrow of a natural transformation
of index diagrams. -/
structure Attachment {K : Type w₁} [Preorder K] {F G : K ⥤ C} (τ : F ⟶ G)
    {k l : K} (φ : k ⟶ l) where
  /-- The source of the generator. -/
  A : C
  /-- The target of the generator. -/
  B : C
  /-- The generator. -/
  generator : A ⟶ B
  /-- The attaching map to the subdiagram. -/
  attaching : A ⟶ F.obj k
  /-- The generator inclusion into the next subdiagram stage. -/
  inclusion : B ⟶ F.obj l
  /-- The generator belongs to the prescribed class. -/
  generator_mem : I generator
  /-- The subdiagram square is a pushout. -/
  sub : IsPushout attaching generator (F.map φ) inclusion
  /-- The square with maps to the original diagram is a pushout. -/
  original : IsPushout (attaching ≫ τ.app k) generator (G.map φ) (inclusion ≫ τ.app l)

namespace Attachment

variable {K : Type w₁} [Preorder K] {L : Type w₂} [Preorder L]
variable {F G : L ⥤ C} {τ : F ⟶ G} {j j' : L} {φ : j ⟶ j'}

/-- Reindex an attachment along a functor, transporting both pushout squares and both attaching
maps in one operation. The endpoint equalities are eliminated before thinness identifies the
index arrows. The generator endpoints stay definitionally unchanged; transports occur only in
the fields which mention the index objects. -/
@[expose]
def reindex (E : K ⥤ L) (a : Attachment (I := I) τ φ) {k k' : K} (ψ : k ⟶ k')
    (hj : j = E.obj k) (hj' : j' = E.obj k') :
    Attachment (I := I) (Functor.whiskerLeft E τ) ψ where
  A := a.A
  B := a.B
  generator := a.generator
  attaching := by
    subst j
    exact a.attaching
  inclusion := by
    subst j'
    exact a.inclusion
  generator_mem := a.generator_mem
  sub := by
    subst j
    subst j'
    have e : φ = E.map ψ := Subsingleton.elim _ _
    subst φ
    exact a.sub
  original := by
    subst j
    subst j'
    have e : φ = E.map ψ := Subsingleton.elim _ _
    subst φ
    exact a.original

/-- Reindexing does not change the generator's source. -/
@[simp] lemma reindex_A (a : Attachment (I := I) τ φ) (E : K ⥤ L)
    {k k' : K} (ψ : k ⟶ k') (hj : j = E.obj k) (hj' : j' = E.obj k') :
    (a.reindex E ψ hj hj').A = a.A := rfl

/-- Reindexing does not change the generator's target. -/
@[simp] lemma reindex_B (a : Attachment (I := I) τ φ) (E : K ⥤ L)
    {k k' : K} (ψ : k ⟶ k') (hj : j = E.obj k) (hj' : j' = E.obj k') :
    (a.reindex E ψ hj hj').B = a.B := rfl

/-- The attaching map after reindexing, with its endpoint transport made explicit. -/
lemma reindex_attaching (a : Attachment (I := I) τ φ) (E : K ⥤ L)
    {k k' : K} (ψ : k ⟶ k') (hj : j = E.obj k) (hj' : j' = E.obj k') :
    (a.reindex E ψ hj hj').attaching =
      a.attaching ≫ eqToHom (congrArg F.obj hj) := by
  subst j
  simp [reindex]

/-- The generator inclusion after reindexing, with its endpoint transport made explicit. -/
lemma reindex_inclusion (a : Attachment (I := I) τ φ) (E : K ⥤ L)
    {k k' : K} (ψ : k ⟶ k') (hj : j = E.obj k) (hj' : j' = E.obj k') :
    (a.reindex E ψ hj hj').inclusion =
      a.inclusion ≫ eqToHom (congrArg F.obj hj') := by
  subst j'
  simp [reindex]

/-- Transport an isomorphism transition along the same endpoint equalities used by `reindex`. -/
lemma isIso_reindex (E : K ⥤ L) [IsIso (F.map φ)] {k k' : K} (ψ : k ⟶ k')
    (hj : j = E.obj k) (hj' : j' = E.obj k') : IsIso ((E ⋙ F).map ψ) := by
  subst j
  subst j'
  have e : φ = E.map ψ := Subsingleton.elim _ _
  subst φ
  change IsIso (F.map (E.map ψ))
  infer_instance

end Attachment

variable {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The inclusion of the selected cells in the original well-order. -/
@[expose]
def cellsOrderEmbedding (d : SubcellDiagram h) : d.cells ↪o J where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- Computation of the selected-cell embedding. -/
@[simp] lemma cellsOrderEmbedding_apply (d : SubcellDiagram h) (j : d.cells) :
    d.cellsOrderEmbedding j = j.val := rfl

/-- The inclusion of an initial-segment cutoff in the original well-order. -/
@[expose]
def cutoffOrderEmbedding (j : J) : Set.Iic j ↪o J where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] in
/-- Computation of the cutoff embedding. -/
@[simp] lemma cutoffOrderEmbedding_apply (j : J) (k : Set.Iic j) :
    cutoffOrderEmbedding j k = k.val := rfl

omit [SuccOrder J] [WellFoundedLT J] in
/-- The cutoff embedding preserves the bottom stage by construction. -/
@[simp] lemma cutoffOrderEmbedding_bot (j : J) : cutoffOrderEmbedding j ⊥ = ⊥ := rfl

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] in
/-- The cutoff embedding sends the top stage to the cutoff index. -/
@[simp] lemma cutoffOrderEmbedding_top (j : J) : cutoffOrderEmbedding j ⊤ = j := rfl

/-- The chosen attachment of a selected cell. -/
@[expose]
noncomputable def attachment (d : SubcellDiagram h) (j : J) (hj : ¬IsMax j)
    (hc : j ∈ d.cells) : Attachment (I := I) d.toOriginal (homOfLE (Order.le_succ j)) := by
  classical
  choose A B p a b hp sq sq' using d.cellular j hj hc
  exact
    { A := A
      B := B
      generator := p
      attaching := a
      inclusion := b
      generator_mem := hp
      sub := sq
      original := sq' }

omit [SuccOrder J] [OrderBot J] [WellFoundedLT J] in
/-- The ambient non-maximality witness needed below an initial-segment cutoff. -/
lemma not_isMax_of_cutoff {j : J} {k : Set.Iic j} (hk : ¬IsMax k) : ¬IsMax k.val := by
  rw [not_isMax_iff] at hk ⊢
  obtain ⟨k', hk'⟩ := hk
  exact ⟨j, lt_of_lt_of_le hk' k'.property⟩

/-- The selected attachment above a cutoff stage, reindexed with both pushout squares at once. -/
@[expose]
noncomputable def cutoffAttachment (d : SubcellDiagram h) (j : J) (k : Set.Iic j)
    (hk : ¬IsMax k) (hc : k.val ∈ d.cells) :
    Attachment (I := I)
      (Functor.whiskerLeft (Set.initialSegIic j).monotone.functor d.toOriginal)
      (homOfLE (Order.le_succ k)) :=
  (d.attachment k.val (not_isMax_of_cutoff hk) hc).reindex
    (Set.initialSegIic j).monotone.functor (homOfLE (Order.le_succ k)) rfl
      (Set.Iic.coe_succ_of_not_isMax hk).symm

/-- The initial-segment cutoff of a selected-cell subdiagram. -/
@[expose]
noncomputable def cutoff (d : SubcellDiagram h) (j : J) : SubcellDiagram (h.iic j) where
  cells := {k | k.val ∈ d.cells}
  F := (Set.initialSegIic j).monotone.functor ⋙ d.F
  toOriginal := Functor.whiskerLeft (Set.initialSegIic j).monotone.functor d.toOriginal
  isWellOrderContinuous := inferInstance
  target := d.F.obj j
  incl :=
    { app k := d.F.map (homOfLE k.property)
      naturality k l φ := by
        simp only [Functor.const_obj_map]
        change d.F.map (homOfLE (leOfHom φ)) ≫ d.F.map (homOfLE l.property) =
          d.F.map (homOfLE k.property) ≫ 𝟙 _
        rw [← d.F.map_comp]
        exact (Category.comp_id _).symm }
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  cellular k hk hc := by
    let a := d.cutoffAttachment j k hk hc
    exact ⟨a.A, a.B, a.generator, a.attaching, a.inclusion, a.generator_mem, a.sub, a.original⟩
  isIso_of_not_mem k hk hc := by
    let _ := d.isIso_of_not_mem k.val (not_isMax_of_cutoff hk) hc
    exact Attachment.isIso_reindex (F := d.F) (φ := homOfLE (Order.le_succ k.val))
      (Set.initialSegIic j).monotone.functor (homOfLE (Order.le_succ k)) rfl
        (Set.Iic.coe_succ_of_not_isMax hk).symm

/-- The selected cells of a cutoff compute by restriction. -/
@[simp] lemma cutoff_cells (d : SubcellDiagram h) (j : J) :
    (d.cutoff j).cells = {k | k.val ∈ d.cells} := rfl

/-- Objects of a cutoff compute through the original subdiagram. -/
@[simp] lemma cutoff_obj (d : SubcellDiagram h) (j : J) (k : Set.Iic j) :
    (d.cutoff j).F.obj k = d.F.obj k.val := rfl

/-- Maps of a cutoff compute through the original subdiagram. -/
@[simp] lemma cutoff_map (d : SubcellDiagram h) (j : J) {k l : Set.Iic j} (φ : k ⟶ l) :
    (d.cutoff j).F.map φ = d.F.map (homOfLE (leOfHom φ)) := rfl

/-- Cutoff maps to the original presentation compute by restriction. -/
@[simp] lemma cutoff_toOriginal_app (d : SubcellDiagram h) (j : J) (k : Set.Iic j) :
    (d.cutoff j).toOriginal.app k = d.toOriginal.app k.val := rfl

/-- Cutoff cocone legs are the original maps to the cutoff stage. -/
@[simp] lemma cutoff_incl_app (d : SubcellDiagram h) (j : J) (k : Set.Iic j) :
    (d.cutoff j).incl.app k = d.F.map (homOfLE k.property) := rfl

/-- The bottom object of a cutoff is the original bottom object. -/
@[simp] lemma cutoff_obj_bot (d : SubcellDiagram h) (j : J) :
    (d.cutoff j).F.obj ⊥ = d.F.obj ⊥ := rfl

/-- The top object of a cutoff is the original object at the cutoff index. -/
@[simp] lemma cutoff_obj_top (d : SubcellDiagram h) (j : J) :
    (d.cutoff j).F.obj ⊤ = d.F.obj j := rfl

/-- The arrow of a cutoff is the original transition from the bottom to the cutoff stage. -/
lemma arrow_cutoff (d : SubcellDiagram h) (j : J) :
    (d.cutoff j).arrow = d.F.map (homOfLE (bot_le : ⊥ ≤ j)) := rfl

/-- Cutoff arrows are actual transfinite composites of cells, using the accepted flattening
result rather than a nested-membership assertion. -/
lemma arrow_cutoff_mem (d : SubcellDiagram h) (j : J) :
    transfiniteCompositions.{w} (pushouts I) (d.cutoff j).arrow :=
  (d.cutoff j).arrow_mem

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
