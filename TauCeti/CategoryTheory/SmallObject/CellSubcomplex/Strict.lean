/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Short
public import Mathlib.CategoryTheory.Limits.Connected

/-!
# Strict selected-cell inclusions

Strict selected-cell data uses the generator endpoints of the total presentation directly. A
strict inclusion preserves these attaching and generator-inclusion maps, making Simpson rigidity
available without equalities between dependent attachment structures.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The chosen attachment of the total presentation. -/
@[expose]
noncomputable def totalAttachment (j : J) (hj : ¬IsMax j) :
    Attachment (I := I) (total (h := h)).toOriginal (homOfLE (Order.le_succ j)) :=
  (total (h := h)).attachment j hj (Set.mem_univ _)

/-- Strict selected-cell attachment data using the total generator endpoints. -/
structure StrictData (d : SubcellDiagram h) where
  /-- The bottom comparison is an isomorphism. -/
  bottom : IsIso (d.toOriginal.app ⊥)
  /-- The attaching map of each selected cell. -/
  attaching : ∀ j (_hj : ¬IsMax j), j ∈ d.cells → ((totalAttachment (h := h) j _hj).A ⟶ d.F.obj j)
  /-- The generator inclusion of each selected cell. -/
  inclusion : ∀ j (_hj : ¬IsMax j), j ∈ d.cells →
    ((totalAttachment (h := h) j _hj).B ⟶ d.F.obj (Order.succ j))
  /-- Each selected cell is a pushout. -/
  sub : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    IsPushout (attaching j _hj _hc) (totalAttachment (h := h) j _hj).generator
      (d.F.map (homOfLE (Order.le_succ j))) (inclusion j _hj _hc)
  /-- The attaching maps lie over the total presentation. -/
  overAttaching : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    attaching j _hj _hc ≫ d.toOriginal.app j = (totalAttachment (h := h) j _hj).attaching
  /-- The generator inclusions lie over the total presentation. -/
  overInclusion : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    inclusion j _hj _hc ≫ d.toOriginal.app (Order.succ j) =
      (totalAttachment (h := h) j _hj).inclusion

namespace StrictData

variable {d : SubcellDiagram h} (sd : StrictData d)

/-- The original square of strict attachment data. -/
lemma original {j : J} (hj : ¬IsMax j) (hc : j ∈ d.cells) :
    IsPushout (sd.attaching j hj hc ≫ d.toOriginal.app j) (totalAttachment (h := h) j hj).generator
      (h.F.map (homOfLE (Order.le_succ j)))
      (sd.inclusion j hj hc ≫ d.toOriginal.app (Order.succ j)) := by
  rw [sd.overAttaching, sd.overInclusion]
  simpa [total, totalAttachment] using (totalAttachment (h := h) j hj).original

/-- Package strict data as an ordinary attachment. -/
@[expose]
noncomputable def attachment {j : J} (hj : ¬IsMax j) (hc : j ∈ d.cells) :
    Attachment (I := I) d.toOriginal (homOfLE (Order.le_succ j)) where
  A := (totalAttachment (h := h) j hj).A
  B := (totalAttachment (h := h) j hj).B
  generator := (totalAttachment (h := h) j hj).generator
  attaching := sd.attaching j hj hc
  inclusion := sd.inclusion j hj hc
  generator_mem := (totalAttachment (h := h) j hj).generator_mem
  sub := sd.sub j hj hc
  original := sd.original hj hc

end StrictData

/-- A selected-cell diagram with strict attachment data. -/
structure StrictObject (h : (pushouts I).TransfiniteCompositionOfShape J f) where
  /-- The underlying selected-cell diagram. -/
  toSubcell : SubcellDiagram h
  /-- The strict attachment data. -/
  data : StrictData toSubcell

namespace StrictObject

/-- The total strict selected-cell object. -/
@[expose]
noncomputable def total : StrictObject h where
  toSubcell := SubcellDiagram.total
  data :=
    { bottom := IsIso.id _
      attaching j hj _ := (totalAttachment (h := h) j hj).attaching
      inclusion j hj _ := (totalAttachment (h := h) j hj).inclusion
      sub j hj _ := (totalAttachment (h := h) j hj).sub
      overAttaching j _ _ := by simp [SubcellDiagram.total, totalAttachment]
      overInclusion j _ _ := by simp [SubcellDiagram.total, totalAttachment] }

/-- The empty strict selected-cell object. -/
@[expose]
noncomputable def empty : StrictObject h where
  toSubcell := SubcellDiagram.empty
  data :=
    { bottom := by
        change IsIso (h.F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊥)))
        rw [show homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 _ from Subsingleton.elim _ _]
        infer_instance
      attaching j _ hc := hc.elim
      inclusion j _ hc := hc.elim
      sub j _ hc := hc.elim
      overAttaching j _ hc := hc.elim
      overInclusion j _ hc := hc.elim }

end StrictObject

/-- A strict inclusion of strict selected-cell objects. -/
structure StrictHom (d e : StrictObject h) where
  /-- The underlying weak inclusion. -/
  toHom : Hom d.toSubcell e.toSubcell
  /-- Compatibility of attaching maps. -/
  attaching : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.toSubcell.cells),
    d.data.attaching j _hj _hc ≫ toHom.stages.app j = e.data.attaching j _hj (toHom.cells _hc)
  /-- Compatibility of generator inclusions. -/
  inclusion : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.toSubcell.cells),
    d.data.inclusion j _hj _hc ≫ toHom.stages.app (Order.succ j) =
      e.data.inclusion j _hj (toHom.cells _hc)

namespace StrictHom

variable {d e : StrictObject h}

/-- Extensionality of strict inclusions. -/
@[ext] lemma ext {m n : StrictHom d e} (hmn : m.toHom = n.toHom) : m = n := by
  cases m
  cases n
  cases hmn
  rfl

/-- The identity strict inclusion. -/
def id (d : StrictObject h) : StrictHom d d where
  toHom := Hom.id d.toSubcell
  attaching j _ _ := by simp [Hom.id]
  inclusion j _ _ := by simp [Hom.id]

/-- Composition of strict inclusions. -/
def comp {d e g : StrictObject h} (m : StrictHom d e) (n : StrictHom e g) : StrictHom d g where
  toHom := Hom.comp m.toHom n.toHom
  attaching j hj hc := by
    change d.data.attaching j hj hc ≫ m.toHom.stages.app j ≫ n.toHom.stages.app j = _
    rw [← Category.assoc, m.attaching, n.attaching]
  inclusion j hj hc := by
    change d.data.inclusion j hj hc ≫ m.toHom.stages.app (Order.succ j) ≫
      n.toHom.stages.app (Order.succ j) = _
    rw [← Category.assoc, m.inclusion, n.inclusion]

/-- The canonical strict inclusion in the total presentation. -/
noncomputable def toTotal (d : StrictObject h) : StrictHom d (StrictObject.total (h := h)) where
  toHom := SubcellDiagram.toTotal d.toSubcell
  attaching := d.data.overAttaching
  inclusion := d.data.overInclusion

/-- Bottom stages of strict maps are determined by the bottom comparison. -/
lemma stages_bot_eq (m n : StrictHom d e) :
    m.toHom.stages.app ⊥ = n.toHom.stages.app ⊥ := by
  let _ := e.data.bottom
  rw [← cancel_mono (e.toSubcell.toOriginal.app ⊥)]
  exact (NatTrans.congr_app m.toHom.overOriginal ⊥).trans
    (NatTrans.congr_app n.toHom.overOriginal ⊥).symm

/-- Strict maps agree at every stage, by transfinite induction. -/
lemma stages_eq (m n : StrictHom d e) : m.toHom.stages = n.toHom.stages := by
  ext j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact stages_bot_eq m n
  | succ j hj ih =>
    by_cases hc : j ∈ d.toSubcell.cells
    · apply (d.data.sub j hj hc).hom_ext
      · rw [m.toHom.stages.naturality, n.toHom.stages.naturality, ih]
      · exact (m.inclusion j hj hc).trans (n.inclusion j hj hc).symm
    · let _ := d.toSubcell.isIso_of_not_mem j hj hc
      apply (cancel_epi (d.toSubcell.F.map (homOfLE (Order.le_succ j)))).1
      rw [m.toHom.stages.naturality, n.toHom.stages.naturality, ih]
  | isSuccLimit j hj ih =>
    apply (d.toSubcell.F.isColimitOfIsWellOrderContinuous j hj).hom_ext
    intro i
    have hm := m.toHom.stages.naturality (homOfLE i.property.le)
    have hn := n.toHom.stages.naturality (homOfLE i.property.le)
    calc
      _ = m.toHom.stages.app i.val ≫ e.toSubcell.F.map
        (homOfLE i.property.le) := hm
      _ = n.toHom.stages.app i.val ≫ e.toSubcell.F.map
        (homOfLE i.property.le) := by
        rw [ih i.val i.property]
      _ = _ := hn.symm

/-- Strict maps agree on targets as well as stages. -/
lemma toHom_eq (m n : StrictHom d e) : m.toHom = n.toHom := by
  apply Hom.ext
  · exact stages_eq m n
  · apply d.toSubcell.isColimit.hom_ext
    intro j
    have hm := NatTrans.congr_app m.toHom.incl j
    have hn := NatTrans.congr_app n.toHom.incl j
    have hm' : m.toHom.stages.app j ≫ e.toSubcell.incl.app j =
        d.toSubcell.incl.app j ≫ m.toHom.target := by simpa using hm
    have hn' : n.toHom.stages.app j ≫ e.toSubcell.incl.app j =
        d.toSubcell.incl.app j ≫ n.toHom.target := by simpa using hn
    rw [← hm', ← hn', stages_eq m n]

/-- Strict maps are unique. -/
lemma eq (m n : StrictHom d e) : m = n := StrictHom.ext (toHom_eq m n)

end StrictHom

/-- The category of strict selected-cell objects. -/
instance : Category (StrictObject h) where
  Hom := StrictHom
  id := StrictHom.id
  comp := StrictHom.comp
  id_comp _f := StrictHom.eq _ _
  comp_id _f := StrictHom.eq _ _
  assoc _f _g _h := StrictHom.eq _ _

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
