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

/-- The stage objects of the total selected-cell diagram. -/
@[simp] lemma total_F_obj (h : (pushouts I).TransfiniteCompositionOfShape J f) (j : J) :
    (total (h := h)).F.obj j = h.F.obj j := rfl

/-- Strict selected-cell attachment data using the total generator endpoints. -/
structure StrictData (d : SubcellDiagram h) where
  /-- The bottom comparison is an isomorphism. -/
  bottom : IsIso (d.toOriginal.app ⊥)
  /-- The attaching map of each selected cell. -/
  attaching : ∀ j (_hj : ¬IsMax j), j ∈ d.cells →
    ((totalAttachment (h := h) j _hj).A ⟶ d.F.obj j)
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
    IsPushout (sd.attaching j hj hc ≫ d.toOriginal.app j)
      (totalAttachment (h := h) j hj).generator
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

/-- A chosen generator at every nonmaximal cell of a presentation. -/
abbrev GeneratorFamily (h : (pushouts I).TransfiniteCompositionOfShape J f) :=
  ∀ (j : J) (_ : ¬IsMax j),
    Attachment (I := I) (total (h := h)).toOriginal (homOfLE (Order.le_succ j))

/-- Strict attachment data relative to an explicitly chosen generator family. -/
structure StrictDataUsing {h : (pushouts I).TransfiniteCompositionOfShape J f}
    (G : GeneratorFamily h) (d : SubcellDiagram h) where
  /-- The bottom comparison is an isomorphism. -/
  bottom : IsIso (d.toOriginal.app ⊥)
  /-- The attaching map of each selected cell. -/
  attaching : ∀ j (hj : ¬IsMax j), j ∈ d.cells → ((G j hj).A ⟶ d.F.obj j)
  /-- The generator inclusion of each selected cell. -/
  inclusion : ∀ j (hj : ¬IsMax j), j ∈ d.cells → ((G j hj).B ⟶ d.F.obj (Order.succ j))
  /-- Each selected cell is a pushout. -/
  sub : ∀ j (hj : ¬IsMax j) (hc : j ∈ d.cells),
    IsPushout (attaching j hj hc) (G j hj).generator
      (d.F.map (homOfLE (Order.le_succ j))) (inclusion j hj hc)
  /-- The attaching maps lie over the total presentation. -/
  overAttaching : ∀ j (hj : ¬IsMax j) (hc : j ∈ d.cells),
    attaching j hj hc ≫ d.toOriginal.app j = (G j hj).attaching
  /-- The generator inclusions lie over the total presentation. -/
  overInclusion : ∀ j (hj : ¬IsMax j) (hc : j ∈ d.cells),
    inclusion j hj hc ≫ d.toOriginal.app (Order.succ j) = (G j hj).inclusion

/-- A selected-cell diagram with strict data relative to a chosen generator family. -/
structure StrictObjectUsing {h : (pushouts I).TransfiniteCompositionOfShape J f}
    (G : GeneratorFamily h) where
  /-- The underlying selected-cell diagram. -/
  toSubcell : SubcellDiagram h
  /-- The strict attachment data. -/
  data : StrictDataUsing G toSubcell

/-- The generators of a cutoff are the ambient generators, reindexed once. -/
noncomputable def cutoffGeneratorFamily (j : J) : GeneratorFamily (h.iic j) :=
  fun k hk => (totalAttachment (h := h) k.val (not_isMax_of_cutoff hk)).reindex
    (Set.initialSegIic j).monotone.functor (homOfLE (Order.le_succ k)) rfl
      (Set.Iic.coe_succ_of_not_isMax hk).symm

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

/-- Transport one strict attachment to a cutoff. -/
noncomputable def cutoffStrictAttachment (d : StrictObject h) (j : J) (k : Set.Iic j)
    (hk : ¬IsMax k) (hc : k.val ∈ d.toSubcell.cells) :
    Attachment (I := I)
      (Functor.whiskerLeft (Set.initialSegIic j).monotone.functor d.toSubcell.toOriginal)
      (homOfLE (Order.le_succ k)) :=
  (d.data.attachment (not_isMax_of_cutoff hk) hc).reindex
    (Set.initialSegIic j).monotone.functor (homOfLE (Order.le_succ k)) rfl
      (Set.Iic.coe_succ_of_not_isMax hk).symm

/-- Strict data restricts to a cutoff relative to the reindexed ambient generator family. -/
noncomputable def cutoffDataUsing (d : StrictObject h) (j : J) :
    StrictDataUsing (cutoffGeneratorFamily (h := h) j) (d.toSubcell.cutoff j) where
  bottom := d.data.bottom
  attaching k hk hc := by
    simpa only [cutoffStrictAttachment, cutoffGeneratorFamily, Attachment.reindex,
      StrictData.attachment, SubcellDiagram.cutoff] using
        (d.cutoffStrictAttachment j k hk hc).attaching
  inclusion k hk hc := by
    simpa only [cutoffStrictAttachment, cutoffGeneratorFamily, Attachment.reindex,
      StrictData.attachment, SubcellDiagram.cutoff] using
        (d.cutoffStrictAttachment j k hk hc).inclusion
  sub k hk hc := by
    simpa only [cutoffStrictAttachment, cutoffGeneratorFamily, id_eq,
      Attachment.reindex, StrictData.attachment, SubcellDiagram.cutoff] using
        (d.cutoffStrictAttachment j k hk hc).sub
  overAttaching k hk hc := by
    simpa [cutoffStrictAttachment, cutoffGeneratorFamily, StrictData.attachment,
      Attachment.reindex_attaching, Attachment.reindex, id_eq,
      CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.iic,
      CategoryTheory.TransfiniteCompositionOfShape.iic] using
        d.data.overAttaching k.val (not_isMax_of_cutoff hk) hc
  overInclusion k hk hc := by
    have hc' : k.val ∈ d.toSubcell.cells := hc
    rw [show hc = hc' from Subsingleton.elim _ _]
    simp only [cutoffStrictAttachment, cutoffGeneratorFamily, _root_.id,
      Attachment.reindex_inclusion, Attachment.reindex_B,
      StrictData.attachment, cutoff_toOriginal_app, cutoff_obj,
      CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.iic,
      CategoryTheory.TransfiniteCompositionOfShape.iic, total_F_obj]
    let w : Order.succ k.val = (Order.succ k).val :=
      (Set.Iic.coe_succ_of_not_isMax hk).symm
    change (d.data.inclusion k.val (not_isMax_of_cutoff hk) hc' ≫
        eqToHom (congrArg d.toSubcell.F.obj w)) ≫
        d.toSubcell.toOriginal.app (Order.succ k).val =
      (totalAttachment (h := h) k.val (not_isMax_of_cutoff hk)).inclusion ≫
        eqToHom (congrArg h.F.obj w)
    rw [Category.assoc, ← eqToHom_naturality, ← Category.assoc, d.data.overInclusion]
    all_goals first | rfl | exact w

/-- The coherent strict cutoff of a strict selected-cell object. -/
noncomputable def cutoff (d : StrictObject h) (j : J) :
    StrictObjectUsing (cutoffGeneratorFamily (h := h) j) where
  toSubcell := d.toSubcell.cutoff j
  data := d.cutoffDataUsing j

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
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

namespace StrictObject

/-- The underlying selected-cell diagram functor. -/
@[expose, implicit_reducible]
def forget : StrictObject h ⥤ SubcellDiagram h where
  obj d := d.toSubcell
  map m := m.toHom

end StrictObject

namespace StrictHom

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C]

/-- Attaching maps from members with a common strict upper bound agree in the staged colimit. -/
lemma attaching_colimit_eq_of_common (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    {a b c : α} (u : a ⟶ c) (v : b ⟶ c)
    (ha : j ∈ (D.obj a).toSubcell.cells) (hb : j ∈ (D.obj b).toSubcell.cells) :
    (D.obj a).data.attaching j hj ha ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) a =
      (D.obj b).data.attaching j hj hb ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) b := by
  have hu : (D.map u).toHom.stages.app j ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) c =
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) a := by
    simpa [Staged.stage, stagedData, forget, StrictObject.forget] using
      (colimit.w (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) u)
  have hv : (D.map v).toHom.stages.app j ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) c =
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) b := by
    simpa [Staged.stage, stagedData, forget, StrictObject.forget] using
      (colimit.w (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) v)
  calc
    _ = ((D.obj a).data.attaching j hj ha ≫ (D.map u).toHom.stages.app j) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) c := by
      rw [Category.assoc, hu]
    _ = (D.obj c).data.attaching j hj ((D.map u).toHom.cells ha) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) c := by
      rw [(D.map u).attaching j hj ha]
    _ = ((D.obj b).data.attaching j hj hb ≫ (D.map v).toHom.stages.app j) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) c := by
      rw [(D.map v).attaching j hj hb]
    _ = _ := by rw [Category.assoc, hv]

/-- Generator inclusions from members with a common strict upper bound agree in the colimit. -/
lemma inclusion_colimit_eq_of_common (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    {a b c : α} (u : a ⟶ c) (v : b ⟶ c)
    (ha : j ∈ (D.obj a).toSubcell.cells) (hb : j ∈ (D.obj b).toSubcell.cells) :
    (D.obj a).data.inclusion j hj ha ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) a =
      (D.obj b).data.inclusion j hj hb ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) b := by
  have hu : (D.map u).toHom.stages.app (Order.succ j) ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) c =
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) a := by
    simpa [Staged.stage, stagedData, forget, StrictObject.forget] using
      (colimit.w (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) u)
  have hv : (D.map v).toHom.stages.app (Order.succ j) ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) c =
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) b := by
    simpa [Staged.stage, stagedData, forget, StrictObject.forget] using
      (colimit.w (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) v)
  calc
    _ = ((D.obj a).data.inclusion j hj ha ≫
        (D.map u).toHom.stages.app (Order.succ j)) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) c := by
      rw [Category.assoc, hu]
    _ = (D.obj c).data.inclusion j hj ((D.map u).toHom.cells ha) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) c := by
      rw [(D.map u).inclusion j hj ha]
    _ = ((D.obj b).data.inclusion j hj hb ≫
        (D.map v).toHom.stages.app (Order.succ j)) ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) c := by
      rw [(D.map v).inclusion j hj hb]
    _ = _ := by rw [Category.assoc, hv]

variable [IsFiltered α]

/-- Attaching maps into a filtered staged union are independent of the selecting member. -/
lemma attaching_colimit_eq (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (a b : α) (ha : j ∈ (D.obj a).toSubcell.cells) (hb : j ∈ (D.obj b).toSubcell.cells) :
    (D.obj a).data.attaching j hj ha ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) a =
      (D.obj b).data.attaching j hj hb ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) b :=
  attaching_colimit_eq_of_common D hj (IsFiltered.leftToMax a b) (IsFiltered.rightToMax a b) ha hb

/-- Generator inclusions into a filtered staged union are independent of the selecting member. -/
lemma inclusion_colimit_eq (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (a b : α) (ha : j ∈ (D.obj a).toSubcell.cells) (hb : j ∈ (D.obj b).toSubcell.cells) :
    (D.obj a).data.inclusion j hj ha ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) a =
      (D.obj b).data.inclusion j hj hb ≫
        colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) b :=
  inclusion_colimit_eq_of_common D hj (IsFiltered.leftToMax a b) (IsFiltered.rightToMax a b) ha hb

end StrictHom

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObject

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]

/-- The strict attaching map induced by choosing a selecting family member. -/
@[expose, implicit_reducible]
noncomputable def unionAttaching (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells (D ⋙ StrictObject.forget)) :
    (totalAttachment (h := h) j hj).A ⟶
      colimit (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) :=
  (D.obj (Classical.choose hc)).data.attaching j hj (Classical.choose_spec hc) ≫
    colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) (Classical.choose hc)

/-- The strict generator inclusion induced by choosing a selecting family member. -/
@[expose, implicit_reducible]
noncomputable def unionInclusion (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells (D ⋙ StrictObject.forget)) :
    (totalAttachment (h := h) j hj).B ⟶
      colimit (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) :=
  (D.obj (Classical.choose hc)).data.inclusion j hj (Classical.choose_spec hc) ≫
    colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j))
      (Classical.choose hc)

/-- The chosen union attaching map agrees with any selecting member. -/
lemma unionAttaching_eq (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells (D ⋙ StrictObject.forget))
    (a : α) (ha : j ∈ (D.obj a).toSubcell.cells) :
    unionAttaching D hj hc = (D.obj a).data.attaching j hj ha ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) a :=
  StrictHom.attaching_colimit_eq D hj (Classical.choose hc) a (Classical.choose_spec hc) ha

/-- The chosen union generator inclusion agrees with any selecting member. -/
lemma unionInclusion_eq (D : α ⥤ StrictObject h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells (D ⋙ StrictObject.forget))
    (a : α) (ha : j ∈ (D.obj a).toSubcell.cells) :
    unionInclusion D hj hc = (D.obj a).data.inclusion j hj ha ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) a :=
  StrictHom.inclusion_colimit_eq D hj (Classical.choose hc) a (Classical.choose_spec hc) ha

/-- The original bottom cocone of strict objects is a colimit. -/
noncomputable def originalBottomIsColimit (D : α ⥤ StrictObject h) :
    IsColimit (originalCocone (D ⋙ StrictObject.forget) ⊥) := by
  let _ : IsConnected α := IsFiltered.isConnected α
  let _ (a : α) : IsIso ((originalCocone (D ⋙ StrictObject.forget) ⊥).ι.app a) :=
    (D.obj a).data.bottom
  let _ : IsIso (originalCocone (D ⋙ StrictObject.forget) ⊥).ι :=
    NatIso.isIso_of_isIso_app _
  exact (originalCocone (D ⋙ StrictObject.forget) ⊥).isColimitOfIsIsoColimMapι

/-- The filtered staged union of strict selected-cell objects. -/
@[expose, implicit_reducible]
noncomputable def union (D : α ⥤ StrictObject h) : StrictObject h where
  toSubcell := SubcellDiagram.union (D ⋙ StrictObject.forget)
  data :=
    { bottom := isIso_unionToOriginal_bot_of_isColimit _ (originalBottomIsColimit D)
      attaching j hj hc := unionAttaching D hj hc
      inclusion j hj hc := unionInclusion D hj hc
      sub j hj hc := by
        let a := Classical.choose hc
        have ha : j ∈ (D.obj a).toSubcell.cells := Classical.choose_spec hc
        rw [unionAttaching_eq D hj hc a ha, unionInclusion_eq D hj hc a ha]
        exact union_isPushout_of_attachment (D ⋙ StrictObject.forget) hj a ha
          ((D.obj a).data.attachment hj ha)
      overAttaching j hj hc := by
        change unionAttaching D hj hc ≫ (unionToOriginal (D ⋙ StrictObject.forget)).app j = _
        let a := Classical.choose hc
        have ha : j ∈ (D.obj a).toSubcell.cells := Classical.choose_spec hc
        rw [unionAttaching_eq D hj hc a ha, Category.assoc, unionToOriginal_ι]
        exact (D.obj a).data.overAttaching j hj ha
      overInclusion j hj hc := by
        change unionInclusion D hj hc ≫
          (unionToOriginal (D ⋙ StrictObject.forget)).app (Order.succ j) = _
        let a := Classical.choose hc
        have ha : j ∈ (D.obj a).toSubcell.cells := Classical.choose_spec hc
        rw [unionInclusion_eq D hj hc a ha, Category.assoc, unionToOriginal_ι]
        exact (D.obj a).data.overInclusion j hj ha }

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObject

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictHom

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]

/-- The canonical strict inclusion of a family member in its filtered staged union. -/
noncomputable def toUnion (D : α ⥤ StrictObject h) (a : α) :
    StrictHom (D.obj a) (StrictObject.union D) where
  toHom := SubcellDiagram.toUnion (D ⋙ StrictObject.forget) a
  attaching j hj hc := by
    change (D.obj a).data.attaching j hj hc ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) j) a =
      StrictObject.unionAttaching D hj
        ((SubcellDiagram.toUnion (D ⋙ StrictObject.forget) a).cells hc)
    exact (StrictObject.unionAttaching_eq D hj
      ((SubcellDiagram.toUnion (D ⋙ StrictObject.forget) a).cells hc) a hc).symm
  inclusion j hj hc := by
    change (D.obj a).data.inclusion j hj hc ≫
      colimit.ι (Staged.stage (stagedData (D ⋙ StrictObject.forget)) (Order.succ j)) a =
      StrictObject.unionInclusion D hj
        ((SubcellDiagram.toUnion (D ⋙ StrictObject.forget) a).cells hc)
    exact (StrictObject.unionInclusion_eq D hj
      ((SubcellDiagram.toUnion (D ⋙ StrictObject.forget) a).cells hc) a hc).symm

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictHom
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]

/-- Full cell coverage propagates an isomorphism at a selected cell to its successor. -/
lemma isIso_unionToOriginal_succ (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells D) [IsIso ((unionToOriginal D).app j)] :
    IsIso ((unionToOriginal D).app (Order.succ j)) := by
  obtain ⟨a, ha⟩ := hc
  let att := unionAttachment D hj a ha
  have sq := att.original.of_left ((unionToOriginal D).naturality
    (homOfLE (Order.le_succ j))).symm att.sub
  exact sq.isIso_inr_of_isIso

/-- If every cell occurs in a filtered family, an initial stage isomorphism propagates to every
stage of the staged union. -/
lemma isIso_unionToOriginal_of_coverage (D : α ⥤ SubcellDiagram h)
    (hbot : IsIso ((unionToOriginal D).app ⊥))
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells D) (j : J) :
    IsIso ((unionToOriginal D).app j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact hbot
  | succ j hj ih =>
    let _ := ih
    exact isIso_unionToOriginal_succ D hj (hc j hj)
  | isSuccLimit m hm ih =>
    let E := (Set.principalSegIio m).monotone.functor
    let _cU := (Set.principalSegIio m).cocone (union D).F
    let _cH := (Set.principalSegIio m).cocone h.F
    let hU := (union D).F.isColimitOfIsWellOrderContinuous m hm
    let hH := h.F.isColimitOfIsWellOrderContinuous m hm
    let _ (i : Set.Iio m) : IsIso ((unionToOriginal D).app i.val) := ih i.val i.property
    let τ : E ⋙ (union D).F ≅ E ⋙ h.F := NatIso.ofComponents
      (fun i => asIso ((unionToOriginal D).app i.val))
      (fun φ => (unionToOriginal D).naturality (E.map φ))
    let e := hU.coconePointsIsoOfNatIso hH τ
    have he : e.hom = (unionToOriginal D).app m := by
      apply hU.hom_ext
      intro i
      rw [hU.comp_coconePointsIsoOfNatIso_hom]
      exact ((unionToOriginal D).naturality (homOfLE i.property.le)).symm
    rw [← he]
    infer_instance

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]

/-- A cell-covering filtered family with the original bottom presents the original arrow. -/
noncomputable def originalArrowIsColimitOfCoverage (D : α ⥤ SubcellDiagram h)
    (hbot : IsIso ((unionToOriginal D).app ⊥))
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells D) :
    IsColimit (originalArrowCocone D) := by
  let _ : IsIso ((union D).toOriginal.app ⊥) := hbot
  let _ (j : J) := isIso_unionToOriginal_of_coverage D hbot hc j
  let τ : (union D).F ≅ h.F := NatIso.ofComponents
    (fun j => asIso ((unionToOriginal D).app j))
    (fun φ => (unionToOriginal D).naturality φ)
  let e := (union D).isColimit.coconePointsIsoOfNatIso h.isColimit τ
  have he : e.hom = targetToOriginal (union D) := by
    apply (union D).isColimit.hom_ext
    intro j
    rw [(union D).isColimit.comp_coconePointsIsoOfNatIso_hom]
    exact (incl_targetToOriginal (union D) j).symm
  let _ : IsIso (targetToOriginal (union D)) := by rw [← he]; infer_instance
  exact originalArrowIsColimitOfIsIso D

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObject

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]

/-- A cell-covering filtered family of strict bounded objects presents the original arrow. -/
noncomputable def originalArrowIsColimitOfCoverage (D : α ⥤ StrictObject h)
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells (D ⋙ StrictObject.forget)) :
    IsColimit (originalArrowCocone (D ⋙ StrictObject.forget)) :=
  SubcellDiagram.originalArrowIsColimitOfCoverage (D ⋙ StrictObject.forget)
    (StrictObject.union D).data.bottom hc

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObject
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wκ wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {α : Type wα} [Category.{wα} α]

/-- A bounded family of attaching maps stabilizes in a cardinal-filtered presentation. -/
lemma attaching_stabilizes (κ : Cardinal.{wκ}) [Fact κ.IsRegular]
    (D : α ⥤ SubcellDiagram h) [EssentiallySmall.{wκ} α] [IsCardinalFiltered α κ]
    {j : J} (hc : IsColimit (originalCocone D j))
    {A : C} [IsCardinalPresentable A κ] {a : α} {ι : Type wκ} (hι : HasCardinalLT ι κ)
    (u : ι → (A ⟶ (D.obj a).F.obj j))
    (hu : ∀ k l, u k ≫ (D.obj a).toOriginal.app j = u l ≫ (D.obj a).toOriginal.app j) :
    ∃ (b : α) (v : a ⟶ b), ∀ k l,
      u k ≫ (D.map v).stages.app j = u l ≫ (D.map v).stages.app j := by
  simpa [originalCocone, Staged.stage, stagedData, forget] using
    (IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT κ hc hι u hu)

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
