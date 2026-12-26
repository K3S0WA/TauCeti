/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.BaseExtension
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.TerminalCell
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Strict

/-!
# Strict data for direct cell constructions

The direct base-extension and terminal-cell constructors carry Simpson's strict attachment data.
Their canonical inclusions are strict as well.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wJ w v u

variable {C : Type u} [Category.{v} C] [HasPushouts C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

namespace BaseChange

variable {d : SubcellDiagram h} (b : BaseChange d)

/-- Strict attachment data transported through explicit pointwise base extension. -/
noncomputable def strictData (sd : StrictData d) (hb : IsIso b.toOriginal) :
    StrictData (subdiagram b) where
  bottom := by
    change IsIso (toOriginalApp b ⊥)
    let _ : IsIso ((bottomBase d.F).app ⊥) := by
      change IsIso (d.F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊥)))
      rw [show homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 _ from Subsingleton.elim _ _]
      infer_instance
    let _ : IsIso (h.F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊥))) := by
      rw [show homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 _ from Subsingleton.elim _ _]
      infer_instance
    let _ : IsIso (PushoutExtension.inr d.F (bottomBase d.F) b.incl ⊥) :=
      (IsPushout.of_hasPushout ((bottomBase d.F).app ⊥) b.incl).isIso_inr_of_isIso
    let _ := hb
    let _ : IsIso (PushoutExtension.inr d.F (bottomBase d.F) b.incl ⊥ ≫
      toOriginalApp b ⊥) := by
      rw [inr_toOriginalApp]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (PushoutExtension.inr d.F (bottomBase d.F) b.incl ⊥) (toOriginalApp b ⊥)
  attaching j hj hc := sd.attaching j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl j
  inclusion j hj hc :=
    sd.inclusion j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl (Order.succ j)
  sub j hj hc := PushoutExtension.isPushout_map d.F (bottomBase d.F) b.incl
    (totalAttachment (h := h) j hj).generator (sd.attaching j hj hc) (sd.inclusion j hj hc)
    (homOfLE (Order.le_succ j)) (sd.sub j hj hc)
  overAttaching j hj hc := by
    change (sd.attaching j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl j) ≫
      toOriginalApp b j = (totalAttachment (h := h) j hj).attaching
    rw [Category.assoc, inl_toOriginalApp]
    exact sd.overAttaching j hj hc
  overInclusion j hj hc := by
    change (sd.inclusion j hj hc ≫
      PushoutExtension.inl d.F (bottomBase d.F) b.incl (Order.succ j)) ≫
      toOriginalApp b (Order.succ j) = (totalAttachment (h := h) j hj).inclusion
    rw [Category.assoc, inl_toOriginalApp]
    exact sd.overInclusion j hj hc

/-- Base extension as a strict selected-cell object. -/
@[expose, implicit_reducible]
noncomputable def strictObject (sd : StrictData d) (hb : IsIso b.toOriginal) : StrictObject h where
  toSubcell := subdiagram b
  data := strictData b sd hb

/-- The canonical old-to-extended stage natural transformation. -/
@[expose, implicit_reducible]
noncomputable def toSubdiagramStages : d.F ⟶ (subdiagram b).F where
  app j := PushoutExtension.inl d.F (bottomBase d.F) b.incl j
  naturality _ _ φ := (PushoutExtension.inl_map d.F (bottomBase d.F) b.incl φ).symm

/-- The canonical inclusion into a base extension. -/
@[expose, implicit_reducible]
noncomputable def toSubdiagram : Hom d (subdiagram b) where
  stages := toSubdiagramStages b
  target := PushoutExtension.targetInl b.incl d.arrow
  cells := fun _ hmem ↦ hmem
  overOriginal := by
    ext j
    exact inl_toOriginalApp b j
  incl := by
    have hq : ∀ j, (bottomBase d.F).app j ≫ d.incl.app j = d.arrow := by
      intro j
      change d.F.map (homOfLE bot_le) ≫ d.incl.app j = d.incl.app ⊥
      simp
    ext j
    change PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫
      PushoutExtension.inclApp d.F (bottomBase d.F) b.incl d.incl d.arrow hq j =
      d.incl.app j ≫ PushoutExtension.targetInl b.incl d.arrow
    exact PushoutExtension.inl_inclApp d.F (bottomBase d.F) b.incl d.incl d.arrow hq j
  cellular j _ _ a := PushoutExtension.isPushout_map d.F (bottomBase d.F) b.incl
    a.generator a.attaching a.inclusion (homOfLE (Order.le_succ j)) a.sub

/-- The canonical strict inclusion into a base extension. -/
@[expose, implicit_reducible]
noncomputable def toStrictObject (sd : StrictData d) (hb : IsIso b.toOriginal) :
    StrictHom ⟨d, sd⟩ (strictObject b sd hb) where
  toHom := toSubdiagram b
  attaching j hj hc := by
    change sd.attaching j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl j =
      sd.attaching j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl j
    rfl
  inclusion j hj hc := by
    change sd.inclusion j hj hc ≫
      PushoutExtension.inl d.F (bottomBase d.F) b.incl (Order.succ j) =
      sd.inclusion j hj hc ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl (Order.succ j)
    rfl

end BaseChange

namespace TerminalCell

variable [OrderTop J] {d : SubcellDiagram h} (sd : StrictData d)

/-- A terminal cell with the total presentation's generator and original inclusion. -/
@[expose, implicit_reducible]
noncomputable def terminal (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j =
      (totalAttachment (h := h) j hj).attaching) : TerminalCell d where
  j := j
  notMax := hj
  succ_top := htop
  A := (totalAttachment (h := h) j hj).A
  B := (totalAttachment (h := h) j hj).B
  generator := (totalAttachment (h := h) j hj).generator
  attaching := u
  inclusion := (totalAttachment (h := h) j hj).inclusion
  generator_mem := (totalAttachment (h := h) j hj).generator_mem
  original := by
    rw [hu]
    simpa [SubcellDiagram.total, totalAttachment] using (totalAttachment (h := h) j hj).original

omit [WellFoundedLT J] [OrderTop J] in
lemma bot_ne_terminal {j : J} (hj : ¬IsMax j) : ⊥ ≠ Order.succ j :=
  (Order.lt_succ_of_le_of_not_isMax bot_le hj).ne

/-- The attaching map of a direct terminal extension at one selected cell. -/
noncomputable def attachingTerminal (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (k : J) (hk : ¬IsMax k) (hc : k ∈ (subdiagram (terminal (d := d) j hj htop u hu)).cells) :
    (totalAttachment (h := h) k hk).A ⟶
      (subdiagram (terminal (d := d) j hj htop u hu)).F.obj k := by
  let t := terminal (d := d) j hj htop u hu
  by_cases hkj : k = j
  · subst k
    exact u ≫ oldToObj t (j_ne_top t)
  · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
    exact sd.attaching k hk hc' ≫ oldToObj t (not_terminal_of_not_isMax t hk)

/-- The generator inclusion of a direct terminal extension at one selected cell. -/
noncomputable def inclusionTerminal (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (k : J) (hk : ¬IsMax k) (hc : k ∈ (subdiagram (terminal (d := d) j hj htop u hu)).cells) :
    (totalAttachment (h := h) k hk).B ⟶
      (subdiagram (terminal (d := d) j hj htop u hu)).F.obj (Order.succ k) := by
  let t := terminal (d := d) j hj htop u hu
  by_cases hkj : k = j
  · subst k
    exact newInr t ≫ topToObj t
  · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
    exact sd.inclusion k hk hc' ≫ oldToObj t
      (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj)

lemma overAttachingTerminal (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (k : J) (hk : ¬IsMax k) (hc : k ∈ (subdiagram (terminal (d := d) j hj htop u hu)).cells) :
    attachingTerminal sd j hj htop u hu k hk hc ≫
      (subdiagram (terminal (d := d) j hj htop u hu)).toOriginal.app k =
      (totalAttachment (h := h) k hk).attaching := by
  let t := terminal (d := d) j hj htop u hu
  unfold attachingTerminal
  by_cases hkj : k = j
  · subst k
    simp only [dite_true]
    change (u ≫ oldToObj t (j_ne_top t)) ≫ toOriginalApp t t.j =
      (totalAttachment (h := h) t.j t.notMax).attaching
    rw [toOriginalApp_of_ne_top t (j_ne_top t)]
    have e : (u ≫ oldToObj t (j_ne_top t)) ≫
        (objToOld t (j_ne_top t) ≫ d.toOriginal.app t.j) = u ≫ d.toOriginal.app t.j := by
      calc
        _ = u ≫ ((oldToObj t (j_ne_top t) ≫ objToOld t (j_ne_top t)) ≫
            d.toOriginal.app t.j) := by simp only [Category.assoc]
        _ = _ := by rw [oldToObj_objToOld]; simp
    rw [e]
    exact hu
  · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
    simp only [hkj]
    change (sd.attaching k hk hc' ≫ oldToObj t (not_terminal_of_not_isMax t hk)) ≫
      toOriginalApp t k = (totalAttachment (h := h) k hk).attaching
    rw [toOriginalApp_of_ne_top t (not_terminal_of_not_isMax t hk)]
    have e : (sd.attaching k hk hc' ≫ oldToObj t (not_terminal_of_not_isMax t hk)) ≫
        (objToOld t (not_terminal_of_not_isMax t hk) ≫ d.toOriginal.app k) =
        sd.attaching k hk hc' ≫ d.toOriginal.app k := by
      calc
        _ = sd.attaching k hk hc' ≫
            ((oldToObj t (not_terminal_of_not_isMax t hk) ≫
              objToOld t (not_terminal_of_not_isMax t hk)) ≫ d.toOriginal.app k) := by
          simp only [Category.assoc]
        _ = _ := by rw [oldToObj_objToOld]; simp
    rw [e, sd.overAttaching]

lemma overInclusionTerminal (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (k : J) (hk : ¬IsMax k) (hc : k ∈ (subdiagram (terminal (d := d) j hj htop u hu)).cells) :
    inclusionTerminal sd j hj htop u hu k hk hc ≫
      (subdiagram (terminal (d := d) j hj htop u hu)).toOriginal.app (Order.succ k) =
      (totalAttachment (h := h) k hk).inclusion := by
  let t := terminal (d := d) j hj htop u hu
  unfold inclusionTerminal
  by_cases hkj : k = j
  · subst k
    simp only [dite_true]
    change (newInr t ≫ topToObj t) ≫ toOriginalApp t (Order.succ t.j) =
      (totalAttachment (h := h) t.j t.notMax).inclusion
    rw [toOriginalApp_top]
    calc
      _ = newInr t ≫ ((topToObj t ≫ objToTop t) ≫ topDesc t) := by
        simp only [Category.assoc]
      _ = newInr t ≫ topDesc t := by rw [topToObj_objToTop]; simp
      _ = t.inclusion := newInr_topDesc t
  · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
    simp only [hkj]
    change (sd.inclusion k hk hc' ≫ oldToObj t
      (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj)) ≫
      toOriginalApp t (Order.succ k) = (totalAttachment (h := h) k hk).inclusion
    rw [toOriginalApp_of_ne_top t (succ_ne_top_of_ne t
      (not_terminal_of_not_isMax t hk) hkj)]
    have e : (sd.inclusion k hk hc' ≫ oldToObj t
        (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj)) ≫
        (objToOld t (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj) ≫
          d.toOriginal.app (Order.succ k)) =
        sd.inclusion k hk hc' ≫ d.toOriginal.app (Order.succ k) := by
      calc
        _ = sd.inclusion k hk hc' ≫
            ((oldToObj t (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj) ≫
              objToOld t (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj)) ≫
              d.toOriginal.app (Order.succ k)) := by simp only [Category.assoc]
        _ = _ := by rw [oldToObj_objToOld]; simp
    rw [e, sd.overInclusion]

/-- Strict attachment data for a direct terminal-cell extension. -/
noncomputable def strictData (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching) :
    StrictData (subdiagram (terminal (d := d) j hj htop u hu)) where
  bottom := by
    let _ := sd.bottom
    change IsIso (toOriginalApp (terminal (d := d) j hj htop u hu) ⊥)
    rw [toOriginalApp_of_ne_top _ (bot_ne_terminal hj)]
    infer_instance
  attaching := attachingTerminal sd j hj htop u hu
  inclusion := inclusionTerminal sd j hj htop u hu
  sub k hk hc := by
    classical
    by_cases hkj : k = j
    · subst k
      simp only [attachingTerminal, inclusionTerminal, dite_true]
      exact terminal_sub (terminal (d := d) j hj htop u hu)
    · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
      simp only [attachingTerminal, inclusionTerminal, hkj]
      exact old_attachment_sub (terminal (d := d) j hj htop u hu) hk hkj (sd.attachment hk hc')
  overAttaching := overAttachingTerminal sd j hj htop u hu
  overInclusion := overInclusionTerminal sd j hj htop u hu

/-- A direct terminal-cell extension as a strict selected-cell object. -/
@[expose, implicit_reducible]
noncomputable def strictObject (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j =
      (totalAttachment (h := h) j hj).attaching) : StrictObject h where
  toSubcell := subdiagram (terminal (d := d) j hj htop u hu)
  data := strictData sd j hj htop u hu

/-- The canonical strict inclusion into a direct terminal-cell extension. -/
@[expose, implicit_reducible]
noncomputable def toStrictObject (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (hc : j ∉ d.cells) : StrictHom ⟨d, sd⟩ (strictObject sd j hj htop u hu) where
  toHom := toSubdiagram (terminal (d := d) j hj htop u hu) hc
  attaching k hk hc' := by
    have hkj : k ≠ j := by
      intro e
      subst k
      exact hc hc'
    have hk' : k ≠ Order.succ j := not_terminal_of_not_isMax (terminal (d := d) j hj htop u hu) hk
    dsimp only [strictObject, strictData, attachingTerminal, inclusionTerminal,
      toSubdiagram_stages, oldStages]
    split_ifs with h'
    · exact (hkj h').elim
    · change sd.attaching k hk hc' ≫ oldStage (terminal (d := d) j hj htop u hu) hc k =
        sd.attaching k hk hc' ≫ oldToObj (terminal (d := d) j hj htop u hu) hk'
      rw [oldStage_of_ne]
  inclusion k hk hc' := by
    have hkj : k ≠ j := by
      intro e
      subst k
      exact hc hc'
    have hk' : k ≠ Order.succ j := not_terminal_of_not_isMax (terminal (d := d) j hj htop u hu) hk
    dsimp only [strictObject, strictData, attachingTerminal, inclusionTerminal,
      toSubdiagram_stages, oldStages]
    split_ifs with h'
    · exact (hkj h').elim
    · have hs' : Order.succ k ≠ Order.succ j := succ_ne_top_of_ne
        (terminal (d := d) j hj htop u hu) hk' hkj
      change sd.inclusion k hk hc' ≫ oldStage (terminal (d := d) j hj htop u hu) hc
        (Order.succ k) = sd.inclusion k hk hc' ≫ oldToObj (terminal (d := d) j hj htop u hu) hs'
      rw [oldStage_of_ne]

end TerminalCell

universe wκ

namespace BaseChange

variable {d : SubcellDiagram h} (b : BaseChange d) (κ : Cardinal.{wJ}) [Fact κ.IsRegular]

/-- Explicit base extension preserves boundedness when the new base is presentable. -/
lemma bounded [LocallySmall.{wJ} C] (hd : Bounded κ d) (hb : IsCardinalPresentable b.base κ) :
    Bounded κ (subdiagram b) where
  cells := hd.cells
  bottom := by
    let _ : IsCardinalPresentable b.base κ := hb
    let _ : IsCardinalPresentable (d.F.obj ⊥) κ := hd.bottom
    have hshape : HasCardinalLT (Arrow WalkingSpan) κ :=
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    let _ (k : WalkingSpan) : IsCardinalPresentable
        ((span ((bottomBase d.F).app ⊥) b.incl).obj k) κ := by
      cases k with
      | none => exact hd.bottom
      | some k => cases k with
        | left => exact hd.bottom
        | right => exact hb
    exact isCardinalPresentable_of_isColimit _
      (IsPushout.of_hasPushout ((bottomBase d.F).app ⊥) b.incl).isColimit κ hshape

end BaseChange

namespace TerminalCell

variable [OrderTop J] {d : SubcellDiagram h} (κ : Cardinal.{wJ}) [Fact κ.IsRegular]

/-- Terminal-cell attachment preserves boundedness. -/
lemma bounded (j : J) (hj : ¬IsMax j) (htop : Order.succ j = ⊤)
    (u : (totalAttachment (h := h) j hj).A ⟶ d.F.obj j)
    (hu : u ≫ d.toOriginal.app j = (totalAttachment (h := h) j hj).attaching)
    (hd : Bounded κ d) : Bounded κ (subdiagram (terminal (d := d) j hj htop u hu)) where
  cells := by
    change HasCardinalLT (insert j d.cells : Set J) κ
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).2
      ((Cardinal.mk_insert_le (s := d.cells) (a := j)).trans_lt
        (Cardinal.add_lt_of_lt (c := κ) (Cardinal.IsRegular.aleph0_le Fact.out)
          ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hd.cells)
          (Cardinal.one_lt_aleph0.trans_le (Cardinal.IsRegular.aleph0_le Fact.out))))
  bottom := by
    let _ := hd.bottom
    exact isCardinalPresentable_of_iso
      (oldStageIso (terminal (d := d) j hj htop u hu) (bot_ne_terminal hj)) κ

end TerminalCell

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
