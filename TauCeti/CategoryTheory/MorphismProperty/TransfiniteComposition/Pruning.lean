/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# Pruning isomorphism successors from well-ordered diagrams

`PruningData` marks stages of a well-ordered diagram for removal. Every removed stage is covered
by its marked predecessor, and the connecting map is an isomorphism. Extending cocones by the
corresponding inverse maps proves that the retained diagram has the same colimit.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation

open CategoryTheory Limits

noncomputable section

universe w v u

variable {C : Type u} [Category.{v} C]
variable {α : Type w} [LinearOrder α] [SuccOrder α] [WellFoundedLT α]
variable (F : α ⥤ C)

/-- Data permitting removal of isomorphism successor stages from a well-ordered diagram. -/
structure PruningData where
  /-- The stages retained by the pruning. -/
  retain : α → Prop
  /-- A covered predecessor of every removed stage. -/
  previous (p : α) : ¬retain p → α
  /-- The marked predecessor covers the removed stage. -/
  covBy (p : α) (hp : ¬retain p) : previous p hp ⋖ p
  /-- The map from the marked predecessor to the removed stage is an isomorphism. -/
  mapIso (p : α) (hp : ¬retain p) : F.obj (previous p hp) ≅ F.obj p
  /-- The marked isomorphism is the diagram map on the covering morphism. -/
  mapIso_hom (p : α) (hp : ¬retain p) :
    (mapIso p hp).hom = F.map (homOfLE (covBy p hp).le)

namespace PruningData

variable (D : PruningData F)

/-- The diagram on the retained stages. -/
@[expose, implicit_reducible]
def functor : Subtype D.retain ⥤ C := (Subtype.val_monotone _).functor ⋙ F

/-- The cocone induced on the retained stages by a cocone on the full diagram. -/
@[expose, implicit_reducible]
def incl {Y : C} (ι : F ⟶ (Functor.const α).obj Y) :
    D.functor ⟶ (Functor.const (Subtype D.retain)).obj Y :=
  Functor.whiskerLeft (Subtype.val_monotone _).functor ι

omit [SuccOrder α] [WellFoundedLT α] in
/-- The marked predecessor map is an isomorphism. -/
lemma map_isIso (p : α) (hp : ¬D.retain p) : IsIso (F.map (homOfLE (D.covBy p hp).le)) := by
  rw [← D.mapIso_hom]
  infer_instance

/-- Extend a cocone leg through omitted stages using inverses of the marked isomorphisms. -/
@[expose, implicit_reducible]
def extendLeg (s : Cocone D.functor) (p : α) : F.obj p ⟶ s.pt := by
  classical
  exact WellFoundedLT.fix (fun p rec ↦
    if hp : D.retain p then s.ι.app ⟨p, hp⟩
    else (D.mapIso p hp).inv ≫ rec (D.previous p hp) (D.covBy p hp).lt) p

omit [SuccOrder α] in
/-- At a retained stage, the extended leg is the given cocone leg. -/
lemma extendLeg_of_retain (s : Cocone D.functor) {p : α} (hp : D.retain p) :
    extendLeg F D s p = s.ι.app ⟨p, hp⟩ := by
  rw [extendLeg, WellFoundedLT.fix_eq, dite_eq_left hp]

omit [SuccOrder α] in
/-- At an omitted stage, the extended leg is obtained from its covered predecessor. -/
lemma extendLeg_of_notRetain (s : Cocone D.functor) {p : α} (hp : ¬D.retain p) :
    extendLeg F D s p = (D.mapIso p hp).inv ≫ extendLeg F D s (D.previous p hp) := by
  rw [extendLeg, WellFoundedLT.fix_eq, dite_eq_right hp]
  rfl

omit [SuccOrder α] in
/-- Naturality of extended legs with a retained target, by induction on the source. -/
lemma extendLeg_naturality_to_retain (s : Cocone D.functor) {q : α} (hq : D.retain q)
    {p : α} (φ : p ⟶ q) : F.map φ ≫ extendLeg F D s q = extendLeg F D s p := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    by_cases hp : D.retain p
    · rw [extendLeg_of_retain F D s hq, extendLeg_of_retain F D s hp]
      rw [Subsingleton.elim φ (homOfLE (leOfHom φ))]
      simpa [functor] using
        s.ι.naturality (homOfLE (leOfHom φ) : (⟨p, hp⟩ : Subtype D.retain) ⟶ ⟨q, hq⟩)
    · by_cases e : p = q
      · exact (hp (e ▸ hq)).elim
      · have hpq : p < q := lt_of_le_of_ne (leOfHom φ) e
        have haq : D.previous p hp ≤ q := (D.covBy p hp).lt.le.trans hpq.le
        have hrec := ih (D.previous p hp) (D.covBy p hp).lt (homOfLE haq)
        rw [extendLeg_of_notRetain F D s hp]
        have hcomp : F.map (homOfLE haq) = F.map (homOfLE (D.covBy p hp).le) ≫
            F.map (homOfLE hpq.le) := by
          rw [← F.map_comp]
          congr 1
        rw [hcomp] at hrec
        rw [Subsingleton.elim φ (homOfLE hpq.le), ← hrec]
        rw [← D.mapIso_hom]
        rw [Category.assoc (D.mapIso p hp).hom]
        simp only [Iso.inv_hom_id_assoc]

omit [SuccOrder α] in
/-- Naturality of all extended cocone legs, by well-founded induction on the target. -/
lemma extendLeg_naturality (s : Cocone D.functor) {p q : α} (φ : p ⟶ q) :
    F.map φ ≫ extendLeg F D s q = extendLeg F D s p := by
  induction q using WellFoundedLT.induction generalizing p with
  | ind q ih =>
    by_cases hq : D.retain q
    · exact extendLeg_naturality_to_retain F D s hq φ
    · by_cases e : p = q
      · subst q
        rw [Subsingleton.elim φ (𝟙 p)]
        simp only [Functor.map_id, Category.id_comp]
      · have hpq : p < q := lt_of_le_of_ne (leOfHom φ) e
        have hpq' : p ≤ D.previous q hq := (D.covBy q hq).le_of_lt hpq
        have hrec := ih (D.previous q hq) (D.covBy q hq).lt (homOfLE hpq')
        rw [extendLeg_of_notRetain F D s hq]
        have hcomp : F.map (homOfLE hpq.le) = F.map (homOfLE hpq') ≫
            F.map (homOfLE (D.covBy q hq).le) := by
          rw [← F.map_comp]
          congr 1
        rw [Subsingleton.elim φ (homOfLE hpq.le), hcomp]
        simpa only [← D.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc] using hrec

/-- A cocone on the retained stages extends canonically to the full diagram. -/
@[expose, implicit_reducible]
def extendCocone (s : Cocone D.functor) : Cocone F where
  pt := s.pt
  ι :=
    { app := extendLeg F D s
      naturality := fun _ _ φ ↦ by
        simpa using extendLeg_naturality F D s φ }

/-- Pruning isomorphism successors preserves a chosen colimit cocone. -/
def isColimit {Y : C} (ι : F ⟶ (Functor.const α).obj Y)
    (h : IsColimit (Cocone.mk Y ι)) : IsColimit (Cocone.mk Y (incl F D ι)) where
  desc s := h.desc (extendCocone F D s)
  fac s := by
    rintro ⟨p, hp⟩
    change ι.app p ≫ h.desc (extendCocone F D s) = s.ι.app ⟨p, hp⟩
    rw [h.fac (extendCocone F D s) p]
    exact extendLeg_of_retain F D s hp
  uniq s m hm := by
    apply h.hom_ext
    intro p
    rw [h.fac]
    change ι.app p ≫ m = extendLeg F D s p
    induction p using WellFoundedLT.induction with
    | ind p ih =>
      by_cases hp : D.retain p
      · rw [extendLeg_of_retain F D s hp]
        exact hm ⟨p, hp⟩
      · rw [extendLeg_of_notRetain F D s hp]
        have hprev := ih (D.previous p hp) (D.covBy p hp).lt
        rw [← hprev]
        have hn : F.map (homOfLE (D.covBy p hp).le) ≫ ι.app p =
            ι.app (D.previous p hp) := by
          simp
        rw [← Category.assoc (D.mapIso p hp).inv (ι.app (D.previous p hp)) m]
        rw [← hn]
        simp only [← D.mapIso_hom, Iso.inv_hom_id_assoc]

end PruningData

end

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.Concatenation
