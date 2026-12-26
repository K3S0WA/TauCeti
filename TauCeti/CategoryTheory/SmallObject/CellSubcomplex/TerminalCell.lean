/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.BaseExtension

/-!
# Attachment of a terminal cell

A terminal attachment changes only the top stage of a selected-cell subdiagram. The new top is
an explicit pushout, and all earlier stages and attachments are retained.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wJ w v u

variable {C : Type u} [Category.{v} C] [HasPushouts C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  [OrderTop J]
 
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- Data for attaching the cell immediately below the top stage. -/
structure TerminalCell (d : SubcellDiagram h) where
  /-- The cell below the top. -/
  j : J
  /-- The cell is not maximal. -/
  notMax : ¬IsMax j
  /-- Its successor is the top stage. -/
  succ_top : Order.succ j = ⊤
  /-- The source of the generator. -/
  A : C
  /-- The target of the generator. -/
  B : C
  /-- The generator. -/
  generator : A ⟶ B
  /-- Its attaching map to the subdiagram. -/
  attaching : A ⟶ d.F.obj j
  /-- Its comparison to the original top stage. -/
  inclusion : B ⟶ h.F.obj (Order.succ j)
  /-- The generator belongs to the prescribed class. -/
  generator_mem : I generator
  /-- The original terminal square is a pushout. -/
  original : IsPushout (attaching ≫ d.toOriginal.app j) generator
    (h.F.map (homOfLE (Order.le_succ j))) inclusion

namespace TerminalCell

variable {d : SubcellDiagram h} (t : TerminalCell d)

omit [HasPushouts C] in
lemma j_ne_top : t.j ≠ (Order.succ t.j) := (Order.lt_succ_of_not_isMax t.notMax).ne

omit [HasPushouts C] in
lemma succ_ne_top_of_ne {k : J} (hk : k ≠ (Order.succ t.j)) (hkj : k ≠ t.j) :
    Order.succ k ≠ (Order.succ t.j) := by
  intro hs
  apply hkj
  by_cases hkm : IsMax k
  · exact (hk (hkm.succ_eq.symm.trans hs)).elim
  · exact (Order.succ_eq_succ_iff_of_not_isMax hkm t.notMax).1 hs

omit [HasPushouts C] in
lemma le_j_of_ne_top {k : J} (hk : k ≠ (Order.succ t.j)) : k ≤ t.j := by
  apply Order.le_of_lt_succ
  have hle : k ≤ (Order.succ t.j) := t.succ_top ▸ le_top
  exact lt_of_le_of_ne hle hk

omit [HasPushouts C] in
include t in
lemma ne_top_of_isSuccLimit {m : J} (hm : Order.IsSuccLimit m) :
    m ≠ (Order.succ t.j) := by
  intro e
  subst m
  exact t.notMax (Order.IsSuccLimit.isMax hm)

omit [HasPushouts C] in
include t in
lemma ne_top_of_mem_Iio {m : J} (hm : m ≠ (Order.succ t.j)) (k : Set.Iio m) :
    k.val ≠ (Order.succ t.j) := by
  intro e
  apply hm
  apply le_antisymm (t.succ_top ▸ le_top)
  rw [← e]
  exact le_of_lt k.property

omit [HasPushouts C] in
lemma not_terminal_of_not_isMax {k : J} (hk : ¬IsMax k) :
    k ≠ (Order.succ t.j) := fun e ↦ hk (e ▸ (t.succ_top.symm ▸ isMax_top))

omit [HasPushouts C] in
lemma terminal_unique {k : J} (hk : (Order.succ t.j) ≤ k) : k = (Order.succ t.j) :=
  le_antisymm (t.succ_top ▸ le_top) hk

/-- The stages of the terminal-cell extension. -/
@[expose, implicit_reducible]
noncomputable def obj (k : J) : C :=
  if k = (Order.succ t.j) then pushout t.attaching t.generator else d.F.obj k

/-- The new pushout inclusion from the old stage at `j`. -/
@[expose, implicit_reducible]
noncomputable def newInl : d.F.obj t.j ⟶ pushout t.attaching t.generator :=
  pushout.inl t.attaching t.generator

/-- The new pushout inclusion from the generator target. -/
@[expose, implicit_reducible]
noncomputable def newInr : t.B ⟶ pushout t.attaching t.generator :=
  pushout.inr t.attaching t.generator

/-- Include the new pushout into the extended top stage. -/
@[expose, implicit_reducible]
noncomputable def topToObj : pushout t.attaching t.generator ⟶ obj t (Order.succ t.j) :=
  eqToHom (by simp [obj])

/-- Forget the extended top stage to the new pushout. -/
@[expose, implicit_reducible]
noncomputable def objToTop : obj t (Order.succ t.j) ⟶ pushout t.attaching t.generator :=
  eqToHom (by simp [obj])

@[simp] lemma topToObj_objToTop : topToObj t ≫ objToTop t = 𝟙 _ := by
  simp [topToObj, objToTop, obj]

@[simp] lemma objToTop_topToObj : objToTop t ≫ topToObj t = 𝟙 _ := by
  simp [topToObj, objToTop, obj]

/-- Forget a non-top extended stage to its old stage. -/
@[expose, implicit_reducible]
noncomputable def objToOld {k : J} (hk : k ≠ (Order.succ t.j)) : obj t k ⟶ d.F.obj k :=
  eqToHom (by simp [obj, hk])

/-- Include an old stage into its non-top extended stage. -/
@[expose, implicit_reducible]
noncomputable def oldToObj {k : J} (hk : k ≠ (Order.succ t.j)) : d.F.obj k ⟶ obj t k :=
  eqToHom (by simp [obj, hk])

@[simp] lemma oldToObj_objToOld {k : J} (hk : k ≠ (Order.succ t.j)) :
    oldToObj t hk ≫ objToOld t hk = 𝟙 _ := by
  simp [oldToObj, objToOld, obj]

@[simp] lemma objToOld_oldToObj {k : J} (hk : k ≠ (Order.succ t.j)) :
    objToOld t hk ≫ oldToObj t hk = 𝟙 _ := by
  simp [oldToObj, objToOld, obj]

noncomputable instance {k : J} (hk : k ≠ (Order.succ t.j)) : IsIso (objToOld t hk) := by
  dsimp [objToOld]
  infer_instance

noncomputable instance {k : J} (hk : k ≠ (Order.succ t.j)) : IsIso (oldToObj t hk) := by
  dsimp [oldToObj]
  infer_instance

/-- The map from a stage to the new top. -/
@[expose, implicit_reducible]
noncomputable def toTop (k : J) : obj t k ⟶ pushout t.attaching t.generator := by
  classical
  by_cases hk : k = (Order.succ t.j)
  · subst k
    exact objToTop t
  · by_cases hkj : k = t.j
    · subst k
      exact objToOld t (j_ne_top t) ≫ newInl t
    · exact objToOld t hk ≫ d.F.map (homOfLE (le_j_of_ne_top t hk)) ≫ newInl t

/-- A transition between extended stages. -/
@[expose, implicit_reducible]
noncomputable def map {k l : J} (φ : k ⟶ l) : obj t k ⟶ obj t l := by
  classical
  by_cases hk : k = (Order.succ t.j)
  · subst k
    have hl : l = (Order.succ t.j) := terminal_unique t (leOfHom φ)
    subst l
    exact 𝟙 _
  · by_cases hl : l = (Order.succ t.j)
    · subst l
      exact toTop t k ≫ topToObj t
    · exact objToOld t hk ≫ d.F.map φ ≫ oldToObj t hl

/-- Composition of terminal-extended transitions. -/
lemma terminal_map_comp {k l m : J} (φ : k ⟶ l) (ψ : l ⟶ m) :
    map t (φ ≫ ψ) = map t φ ≫ map t ψ := by
    classical
    by_cases hk : k = (Order.succ t.j)
    · subst k
      have hl : l = (Order.succ t.j) := terminal_unique t (leOfHom φ)
      subst l
      have hm : m = (Order.succ t.j) := terminal_unique t (leOfHom ψ)
      subst m
      simp [map]
    · by_cases hm : m = (Order.succ t.j)
      · subst m
        by_cases hl : l = (Order.succ t.j)
        · subst l
          simp [map, hk]
        · by_cases hkj : k = t.j
          · subst k
            by_cases hlj : l = t.j
            · subst l
              have e : φ = 𝟙 t.j := Subsingleton.elim _ _
              subst φ
              simp [map, toTop, j_ne_top, objToOld, oldToObj, obj]
            · have e : l = t.j := le_antisymm (le_j_of_ne_top t hl) (leOfHom φ)
              exact (hlj e).elim
          · by_cases hlj : l = t.j
            · subst l
              have e : φ = homOfLE (le_j_of_ne_top t hk) := Subsingleton.elim _ _
              rw [e]
              simp [map, hk, toTop, hkj, j_ne_top, objToOld, oldToObj, obj]
            · have e : φ ≫ homOfLE (le_j_of_ne_top t hl) =
                homOfLE (le_j_of_ne_top t hk) := Subsingleton.elim _ _
              have he : d.F.map (homOfLE (le_j_of_ne_top t hk)) =
                  d.F.map φ ≫ d.F.map (homOfLE (le_j_of_ne_top t hl)) := by
                rw [← d.F.map_comp, e]
              simpa [map, hk, hl, toTop, hkj, hlj, objToOld, oldToObj, topToObj,
                obj, Category.assoc] using
                congrArg (fun q ↦ objToOld t hk ≫ q ≫ newInl t ≫ topToObj t) he
      · have hl : l ≠ (Order.succ t.j) := by
          intro hl
          subst l
          exact hm (terminal_unique t (leOfHom ψ))
        simp [map, hk, hl, hm, objToOld, oldToObj, obj, Category.assoc]

/-- The terminal-cell extension as a diagram. -/
@[expose, implicit_reducible]
noncomputable def diagram : J ⥤ C where
  obj := obj t
  map := map t
  map_id k := by
    classical
    by_cases hk : k = (Order.succ t.j)
    · subst k
      simp [map]
    · simp [map, hk, objToOld, oldToObj, obj]
  map_comp := terminal_map_comp t

/-- The maps to the new top are natural for the extended diagram. -/
lemma toTop_naturality {k l : J} (φ : k ⟶ l) : map t φ ≫ toTop t l = toTop t k := by
  classical
  by_cases hl : l = (Order.succ t.j)
  · subst l
    by_cases hk : k = (Order.succ t.j)
    · subst k
      simp [map, toTop, obj]
    · simp [map, hk, toTop, obj]
  · have hk : k ≠ (Order.succ t.j) := by
      intro hk
      subst k
      exact hl (terminal_unique t (leOfHom φ))
    by_cases hkj : k = t.j
    · subst k
      by_cases hlj : l = t.j
      · subst l
        have e : φ = 𝟙 t.j := Subsingleton.elim _ _
        subst φ
        simp [map, toTop, j_ne_top, objToOld, oldToObj, obj]
      · have e : l = t.j := le_antisymm (le_j_of_ne_top t hl) (leOfHom φ)
        exact (hlj e).elim
    · by_cases hlj : l = t.j
      · subst l
        have e : φ = homOfLE (le_j_of_ne_top t hk) := Subsingleton.elim _ _
        rw [e]
        simp [map, hk, toTop, hkj, j_ne_top, objToOld, oldToObj, obj]
      · have e : φ ≫ homOfLE (le_j_of_ne_top t hl) =
          homOfLE (le_j_of_ne_top t hk) := Subsingleton.elim _ _
        have he : d.F.map (homOfLE (le_j_of_ne_top t hk)) =
            d.F.map φ ≫ d.F.map (homOfLE (le_j_of_ne_top t hl)) := by
          rw [← d.F.map_comp, e]
        simpa [map, hk, hl, toTop, hkj, hlj, objToOld, oldToObj, obj,
          Category.assoc] using
          congrArg (fun q ↦ objToOld t hk ≫ q ≫ newInl t) he.symm

lemma toTop_of_j : toTop t t.j = objToOld t (j_ne_top t) ≫ newInl t := by
  simp [toTop, j_ne_top]

lemma toTop_of_ne {k : J} (hk : k ≠ (Order.succ t.j)) (hkj : k ≠ t.j) :
    toTop t k = objToOld t hk ≫ d.F.map (homOfLE (le_j_of_ne_top t hk)) ≫ newInl t := by
  simp [toTop, hk, hkj]

lemma toTop_top : toTop t (Order.succ t.j) = objToTop t := by
  simp [toTop]

lemma map_of_top {k : J} (φ : k ⟶ (Order.succ t.j)) (hk : k ≠ (Order.succ t.j)) :
    map t φ = toTop t k ≫ topToObj t := by
  simp [map, hk]

/-- The comparison from the new pushout to the original top stage. -/
@[expose, implicit_reducible]
noncomputable def topDesc : pushout t.attaching t.generator ⟶ h.F.obj (Order.succ t.j) :=
  pushout.desc (d.toOriginal.app t.j ≫ h.F.map (homOfLE (Order.le_succ t.j)))
    t.inclusion (by simpa only [Category.assoc] using t.original.w)

@[simp] lemma newInl_topDesc : newInl t ≫ topDesc t =
    d.toOriginal.app t.j ≫ h.F.map (homOfLE (Order.le_succ t.j)) := by
  apply pushout.inl_desc

@[simp] lemma newInr_topDesc : newInr t ≫ topDesc t = t.inclusion := by
  apply pushout.inr_desc

/-- The comparison from an extended stage to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def toOriginalApp (k : J) : obj t k ⟶ h.F.obj k := by
  classical
  by_cases hk : k = (Order.succ t.j)
  · subst k
    exact objToTop t ≫ topDesc t
  · exact objToOld t hk ≫ d.toOriginal.app k

lemma toOriginalApp_of_ne_top {k : J} (hk : k ≠ (Order.succ t.j)) :
    toOriginalApp t k = objToOld t hk ≫ d.toOriginal.app k := by
  simp [toOriginalApp, hk]

lemma toOriginal_top_cancel (k : J) :
    (toTop t k ≫ topToObj t) ≫ toOriginalApp t (Order.succ t.j) = toTop t k ≫ topDesc t := by
  calc
    _ = toTop t k ≫ ((topToObj t ≫ objToTop t) ≫ topDesc t) := by
      simp only [toOriginalApp, dite_true, Category.assoc]
    _ = toTop t k ≫ topDesc t := by rw [topToObj_objToTop]; simp

lemma toOriginal_toTop {k : J} (φ : k ⟶ (Order.succ t.j)) :
    map t φ ≫ toOriginalApp t (Order.succ t.j) = toOriginalApp t k ≫ h.F.map φ := by
  classical
  by_cases hk : k = (Order.succ t.j)
  · subst k
    have e : φ = 𝟙 _ := Subsingleton.elim _ _
    subst φ
    simp [map, toOriginalApp, objToTop, obj]
  · rw [map_of_top t φ hk, toOriginal_top_cancel]
    by_cases hkj : k = t.j
    · subst k
      have e : φ = homOfLE (Order.le_succ t.j) := Subsingleton.elim _ _
      rw [toTop_of_j, toOriginalApp_of_ne_top t (j_ne_top t)]
      simp only [Category.assoc, newInl_topDesc, e]
    · have he : d.F.map (homOfLE (le_j_of_ne_top t hk)) ≫ d.toOriginal.app t.j ≫
          h.F.map (homOfLE (Order.le_succ t.j)) =
          d.toOriginal.app k ≫ h.F.map φ := by
        rw [← Category.assoc, d.toOriginal.naturality]
        simp only [Category.assoc, ← h.F.map_comp]
        apply congrArg (fun q ↦ d.toOriginal.app k ≫ q)
        apply congrArg h.F.map
        subsingleton
      rw [toTop_of_ne t hk hkj, toOriginalApp_of_ne_top t hk]
      simpa only [Category.assoc, newInl_topDesc] using
        congrArg (fun q ↦ objToOld t hk ≫ q) he

lemma map_of_ne_top {k l : J} (φ : k ⟶ l)
    (hk : k ≠ (Order.succ t.j)) (hl : l ≠ (Order.succ t.j)) :
    map t φ = objToOld t hk ≫ d.F.map φ ≫ oldToObj t hl := by
  simp [map, hk, hl]

/-- The natural comparison to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def comparison : diagram t ⟶ h.F where
  app := toOriginalApp t
  naturality k l φ := by
    classical
    by_cases hl : l = (Order.succ t.j)
    · subst l
      exact toOriginal_toTop t φ
    · have hk : k ≠ (Order.succ t.j) := by
        intro hk
        subst k
        exact hl (terminal_unique t (leOfHom φ))
      change map t φ ≫ toOriginalApp t l = toOriginalApp t k ≫ h.F.map φ
      rw [map_of_ne_top t φ hk hl, toOriginalApp_of_ne_top t hl,
        toOriginalApp_of_ne_top t hk]
      calc
        _ = objToOld t hk ≫ d.F.map φ ≫
            ((oldToObj t hl ≫ objToOld t hl) ≫ d.toOriginal.app l) := by
          simp only [Category.assoc]
        _ = objToOld t hk ≫ (d.F.map φ ≫ d.toOriginal.app l) := by
          rw [oldToObj_objToOld]
          simp only [Category.id_comp]
        _ = objToOld t hk ≫ (d.toOriginal.app k ≫ h.F.map φ) := by
          rw [d.toOriginal.naturality]
        _ = (objToOld t hk ≫ d.toOriginal.app k) ≫ h.F.map φ :=
          (Category.assoc _ _ _).symm

@[simp] lemma diagram_obj (k : J) : (diagram t).obj k = obj t k := rfl

@[simp] lemma diagram_map {k l : J} (φ : k ⟶ l) : (diagram t).map φ = map t φ := rfl

/-- The identity isomorphism between an old non-top stage and its extension. -/
@[expose, implicit_reducible]
noncomputable def oldStageIso {k : J} (hk : k ≠ (Order.succ t.j)) : d.F.obj k ≅ obj t k :=
  eqToIso (by simp [obj, hk])

/-- The explicit terminal cocone on the extended diagram. -/
@[expose, implicit_reducible]
noncomputable def incl : diagram t ⟶ (Functor.const J).obj (pushout t.attaching t.generator) where
  app := toTop t
  naturality k l φ := by
    have h := toTop_naturality t φ
    simpa using h

/-- The extended target is the colimit at the terminal stage. -/
noncomputable def isColimit : IsColimit (Cocone.mk (pushout t.attaching t.generator) (incl t)) := by
  let ht : IsTerminal (Order.succ t.j) := t.succ_top.symm ▸ isTerminalTop
  apply IsColimit.ofIsoColimit (colimitOfDiagramTerminal ht (diagram t))
  exact Cocone.ext (eqToIso (by simp [obj])) (fun k ↦ by
    change map t (homOfLE (t.succ_top ▸ le_top : k ≤ (Order.succ t.j))) ≫
      objToTop t = toTop t k
    rw [← toTop_top]
    exact toTop_naturality t (homOfLE (t.succ_top ▸ le_top : k ≤ (Order.succ t.j))))

/-- The old and extended prefixes below a non-top stage are naturally isomorphic. -/
@[expose, implicit_reducible]
noncomputable def prefixIso {m : J} (hm : m ≠ (Order.succ t.j)) :
    (Set.principalSegIio m).monotone.functor ⋙ d.F ≅
      (Set.principalSegIio m).monotone.functor ⋙ diagram t :=
  NatIso.ofComponents
    (fun k ↦ oldStageIso t (ne_top_of_mem_Iio t hm k))
    (fun {k l} φ ↦ by
      have hk : k.val ≠ (Order.succ t.j) := ne_top_of_mem_Iio t hm k
      have hl : l.val ≠ (Order.succ t.j) := ne_top_of_mem_Iio t hm l
      change d.F.map (homOfLE (leOfHom φ)) ≫ (oldStageIso t hl).hom =
        (oldStageIso t hk).hom ≫ map t (homOfLE (leOfHom φ))
      rw [map_of_ne_top]
      change d.F.map (homOfLE (leOfHom φ)) ≫ oldToObj t hl =
        oldToObj t hk ≫ (objToOld t hk ≫ d.F.map (homOfLE (leOfHom φ)) ≫ oldToObj t hl)
      simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp])

/-- The old prefix colimit transports to the terminal-extended prefix. -/
noncomputable def isColimitPrefix {m : J} (hm : m ≠ (Order.succ t.j))
    (hc : IsColimit ((Set.principalSegIio m).cocone d.F)) :
    IsColimit ((Set.principalSegIio m).cocone (diagram t)) := by
  let α := prefixIso (d := d) (m := m) t hm
  let w : (Cocone.precompose α.inv).obj ((Set.principalSegIio m).cocone d.F) ≅
      (Set.principalSegIio m).cocone (diagram t) :=
    Cocone.ext (oldStageIso t hm) (fun k ↦ by
      have hk : k.val ≠ (Order.succ t.j) := ne_top_of_mem_Iio t hm k
      simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, α, prefixIso,
        NatIso.ofComponents_inv_app]
      change ((oldStageIso t hk).inv ≫
        d.F.map (homOfLE (show k.val ≤ m from le_of_lt k.property))) ≫
        (oldStageIso t hm).hom = map t (homOfLE (show k.val ≤ m from le_of_lt k.property))
      rw [map_of_ne_top t (homOfLE (show k.val ≤ m from le_of_lt k.property)) hk hm]
      simp [oldStageIso, objToOld, oldToObj, obj])
  exact (IsColimit.equivOfNatIsoOfIso α _ _ w).toFun hc

/-- The identity isomorphism from the new pushout to the extended top. -/
@[expose, implicit_reducible]
noncomputable def newTopIso : pushout t.attaching t.generator ≅ obj t (Order.succ t.j) :=
  eqToIso (by simp [obj])

lemma toOriginalApp_top : toOriginalApp t (Order.succ t.j) = objToTop t ≫ topDesc t := by
  simp [toOriginalApp]

lemma old_attachment_sub {k : J} (hk : ¬IsMax k)
    (hkj : k ≠ t.j) (a : Attachment (I := I) d.toOriginal
      (homOfLE (Order.le_succ k))) :
    IsPushout (a.attaching ≫ oldToObj t (not_terminal_of_not_isMax t hk)) a.generator
      (map t (homOfLE (Order.le_succ k)))
      (a.inclusion ≫ oldToObj t
        (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj)) := by
  let hk' : k ≠ (Order.succ t.j) := not_terminal_of_not_isMax t hk
  let hs' : Order.succ k ≠ (Order.succ t.j) := succ_ne_top_of_ne t hk' hkj
  apply a.sub.of_iso (Iso.refl _) (oldStageIso t hk') (Iso.refl _) (oldStageIso t hs')
  · simp [oldStageIso, oldToObj]
  · simp
  · rw [map_of_ne_top t (homOfLE (Order.le_succ k)) hk' hs']
    change d.F.map (homOfLE (Order.le_succ k)) ≫ oldToObj t hs' =
      oldToObj t hk' ≫ (objToOld t hk' ≫ d.F.map (homOfLE (Order.le_succ k)) ≫
        oldToObj t hs')
    simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp]
  · simp [oldStageIso, oldToObj]

lemma old_attachment_original {k : J} (hk : ¬IsMax k)
    (hkj : k ≠ t.j) (a : Attachment (I := I) d.toOriginal
      (homOfLE (Order.le_succ k))) :
    IsPushout (a.attaching ≫ oldToObj t (not_terminal_of_not_isMax t hk) ≫
      (comparison t).app k) a.generator (h.F.map (homOfLE (Order.le_succ k)))
      (a.inclusion ≫ oldToObj t (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj) ≫
        (comparison t).app (Order.succ k)) := by
  let hk' : k ≠ (Order.succ t.j) := not_terminal_of_not_isMax t hk
  let hs' : Order.succ k ≠ (Order.succ t.j) := succ_ne_top_of_ne t hk' hkj
  change IsPushout (a.attaching ≫ oldToObj t hk' ≫ toOriginalApp t k) a.generator
    (h.F.map (homOfLE (Order.le_succ k)))
    (a.inclusion ≫ oldToObj t hs' ≫ toOriginalApp t (Order.succ k))
  rw [toOriginalApp_of_ne_top t hk', toOriginalApp_of_ne_top t hs']
  have e₁ : a.attaching ≫ oldToObj t hk' ≫ (objToOld t hk' ≫ d.toOriginal.app k) =
      a.attaching ≫ d.toOriginal.app k := by
    calc
      _ = a.attaching ≫ ((oldToObj t hk' ≫ objToOld t hk') ≫ d.toOriginal.app k) := by
        simp only [Category.assoc]
      _ = _ := by rw [oldToObj_objToOld]; simp
  have e₂ : a.inclusion ≫ oldToObj t hs' ≫
      (objToOld t hs' ≫ d.toOriginal.app (Order.succ k)) =
      a.inclusion ≫ d.toOriginal.app (Order.succ k) := by
    calc
      _ = a.inclusion ≫ ((oldToObj t hs' ≫ objToOld t hs') ≫
          d.toOriginal.app (Order.succ k)) := by simp only [Category.assoc]
      _ = _ := by rw [oldToObj_objToOld]; simp
  rw [e₁, e₂]
  exact a.original

lemma terminal_sub : IsPushout (t.attaching ≫ oldToObj t (j_ne_top t)) t.generator
    (map t (homOfLE (Order.le_succ t.j))) (newInr t ≫ topToObj t) := by
  apply (IsPushout.of_hasPushout t.attaching t.generator).of_iso (Iso.refl _)
    (oldStageIso t (j_ne_top t)) (Iso.refl _) (newTopIso t)
  · simp [oldStageIso, oldToObj]
  · simp
  · rw [map_of_top t (homOfLE (Order.le_succ t.j)) (j_ne_top t), toTop_of_j]
    simp [oldStageIso, newTopIso, newInl, objToOld, topToObj, Category.assoc]
  · simp [newTopIso, newInr, topToObj]

lemma terminal_original : IsPushout
    (t.attaching ≫ oldToObj t (j_ne_top t) ≫ (comparison t).app t.j) t.generator
    (h.F.map (homOfLE (Order.le_succ t.j)))
    (newInr t ≫ topToObj t ≫ (comparison t).app (Order.succ t.j)) := by
  change IsPushout (t.attaching ≫ oldToObj t (j_ne_top t) ≫ toOriginalApp t t.j)
    t.generator (h.F.map (homOfLE (Order.le_succ t.j)))
    (newInr t ≫ topToObj t ≫ toOriginalApp t (Order.succ t.j))
  rw [toOriginalApp_of_ne_top t (j_ne_top t), toOriginalApp_top]
  have e₁ : t.attaching ≫ oldToObj t (j_ne_top t) ≫
      (objToOld t (j_ne_top t) ≫ d.toOriginal.app t.j) =
      t.attaching ≫ d.toOriginal.app t.j := by
    calc
      _ = t.attaching ≫ ((oldToObj t (j_ne_top t) ≫ objToOld t (j_ne_top t)) ≫
          d.toOriginal.app t.j) := by simp only [Category.assoc]
      _ = _ := by rw [oldToObj_objToOld]; simp
  have e₂ : newInr t ≫ topToObj t ≫ (objToTop t ≫ topDesc t) = t.inclusion := by
    calc
      _ = newInr t ≫ ((topToObj t ≫ objToTop t) ≫ topDesc t) := by
        simp only [Category.assoc]
      _ = newInr t ≫ topDesc t := by rw [topToObj_objToTop]; simp
      _ = t.inclusion := newInr_topDesc t
  rw [e₁, e₂]
  exact t.original

/-- Attach `t` as the unique new cell of a selected-cell subdiagram. -/
@[expose, implicit_reducible]
noncomputable def subdiagram : SubcellDiagram h where
  cells := insert t.j d.cells
  F := diagram t
  toOriginal := comparison t
  isWellOrderContinuous := ⟨fun m hm ↦ ⟨isColimitPrefix t (ne_top_of_isSuccLimit t hm)
    (d.F.isColimitOfIsWellOrderContinuous m hm)⟩⟩
  target := pushout t.attaching t.generator
  incl := incl t
  isColimit := isColimit t
  cellular k hk hc := by
    classical
    by_cases hkj : k = t.j
    · subst k
      exact ⟨t.A, t.B, t.generator, t.attaching ≫ oldToObj t (j_ne_top t),
        newInr t ≫ topToObj t, t.generator_mem, terminal_sub t,
        by simpa only [Category.assoc] using terminal_original t⟩
    · have hc' : k ∈ d.cells := (Set.mem_insert_iff.mp hc).resolve_left hkj
      let a := d.attachment k hk hc'
      exact ⟨a.A, a.B, a.generator, a.attaching ≫ oldToObj t (not_terminal_of_not_isMax t hk),
        a.inclusion ≫ oldToObj t (succ_ne_top_of_ne t (not_terminal_of_not_isMax t hk) hkj),
        a.generator_mem, old_attachment_sub t hk hkj a,
        by simpa only [Category.assoc] using old_attachment_original t hk hkj a⟩
  isIso_of_not_mem k hk hc := by
    have hkj : k ≠ t.j := by
      intro e
      subst k
      exact hc (Set.mem_insert _ _)
    have hc' : k ∉ d.cells := fun hmem ↦ hc (Set.mem_insert_of_mem _ hmem)
    have hk' : k ≠ (Order.succ t.j) := not_terminal_of_not_isMax t hk
    have hs' : Order.succ k ≠ (Order.succ t.j) := succ_ne_top_of_ne t hk' hkj
    let _ := d.isIso_of_not_mem k hk hc'
    change IsIso (map t (homOfLE (Order.le_succ k)))
    rw [map_of_ne_top t (homOfLE (Order.le_succ k)) hk' hs']
    infer_instance

@[simp] lemma subdiagram_cells : (subdiagram t).cells = insert t.j d.cells := rfl

@[simp] lemma subdiagram_obj (k : J) : (subdiagram t).F.obj k = obj t k := rfl

@[simp] lemma subdiagram_toOriginal (k : J) :
    (subdiagram t).toOriginal.app k = toOriginalApp t k := rfl

/-- The inverse of the old transition at the newly selected terminal cell. -/
@[expose, implicit_reducible]
noncomputable def oldStepInv (hc : t.j ∉ d.cells) :
    d.F.obj (Order.succ t.j) ⟶ d.F.obj t.j := by
  let _ := d.isIso_of_not_mem t.j t.notMax hc
  exact inv (d.F.map (homOfLE (Order.le_succ t.j)))

omit [HasPushouts C] in
@[simp] lemma map_oldStepInv (hc : t.j ∉ d.cells) :
    d.F.map (homOfLE (Order.le_succ t.j)) ≫ oldStepInv t hc = 𝟙 _ := by
  simp [oldStepInv]

omit [HasPushouts C] in
@[simp] lemma oldStepInv_map (hc : t.j ∉ d.cells) :
    oldStepInv t hc ≫ d.F.map (homOfLE (Order.le_succ t.j)) = 𝟙 _ := by
  simp [oldStepInv]

/-- The stage map from the old subdiagram to its terminal-cell extension. -/
@[expose, implicit_reducible]
noncomputable def oldStage (hc : t.j ∉ d.cells) (k : J) : d.F.obj k ⟶ obj t k := by
  classical
  by_cases hk : k = (Order.succ t.j)
  · subst k
    let _ := d.isIso_of_not_mem t.j t.notMax hc
    exact oldStepInv t hc ≫ newInl t ≫ topToObj t
  · exact oldToObj t hk

lemma oldStage_of_ne (hc : t.j ∉ d.cells) {k : J} (hk : k ≠ (Order.succ t.j)) :
    oldStage t hc k = oldToObj t hk := by
  simp [oldStage, hk]

lemma oldStage_terminal (hc : t.j ∉ d.cells) :
    oldStage t hc (Order.succ t.j) =
      oldStepInv t hc ≫ newInl t ≫ topToObj t := by
  let _ := d.isIso_of_not_mem t.j t.notMax hc
  simp [oldStage]

lemma oldStage_naturality (hc : t.j ∉ d.cells) {k l : J} (φ : k ⟶ l) :
    d.F.map φ ≫ oldStage t hc l = oldStage t hc k ≫ map t φ := by
  classical
  let _ := d.isIso_of_not_mem t.j t.notMax hc
  by_cases hl : l = (Order.succ t.j)
  · subst l
    by_cases hk : k = (Order.succ t.j)
    · subst k
      have e : φ = 𝟙 _ := Subsingleton.elim _ _
      subst φ
      simp [oldStage, map]
    · by_cases hkj : k = t.j
      · subst k
        have e : φ = homOfLE (Order.le_succ t.j) := Subsingleton.elim _ _
        rw [e, oldStage_terminal t hc, oldStage_of_ne t hc (j_ne_top t),
          map_of_top t (homOfLE (Order.le_succ t.j)) (j_ne_top t), toTop_of_j]
        calc
          _ = (d.F.map (homOfLE (Order.le_succ t.j)) ≫ oldStepInv t hc) ≫
              newInl t ≫ topToObj t := by simp only [Category.assoc]
          _ = newInl t ≫ topToObj t := by rw [map_oldStepInv]; simp
          _ = oldToObj t (j_ne_top t) ≫ (objToOld t (j_ne_top t) ≫ newInl t) ≫
              topToObj t := by
            simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp]
      · have hle : k ≤ t.j := le_j_of_ne_top t hk
        have e : d.F.map φ = d.F.map (homOfLE hle) ≫
            d.F.map (homOfLE (Order.le_succ t.j)) := by
          rw [← d.F.map_comp]
          apply congrArg d.F.map
          subsingleton
        rw [oldStage_of_ne t hc hk, oldStage_terminal t hc,
          map_of_top t φ hk, toTop_of_ne t hk hkj, e]
        calc
          _ = d.F.map (homOfLE hle) ≫
              ((d.F.map (homOfLE (Order.le_succ t.j)) ≫ oldStepInv t hc) ≫
                newInl t ≫ topToObj t) := by simp only [Category.assoc]
          _ = d.F.map (homOfLE hle) ≫ newInl t ≫ topToObj t := by
            rw [map_oldStepInv]
            simp
          _ = oldToObj t hk ≫ (objToOld t hk ≫ d.F.map (homOfLE hle) ≫ newInl t) ≫
              topToObj t := by
            simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp]
  · have hk : k ≠ (Order.succ t.j) := by
      intro e
      subst k
      exact hl (terminal_unique t (leOfHom φ))
    rw [oldStage_of_ne t hc hk, oldStage_of_ne t hc hl, map_of_ne_top t φ hk hl]
    simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp]

lemma newInl_original : newInl t ≫ topToObj t ≫ (objToTop t ≫ topDesc t) =
    d.toOriginal.app t.j ≫ h.F.map (homOfLE (Order.le_succ t.j)) := by
  calc
    _ = newInl t ≫ ((topToObj t ≫ objToTop t) ≫ topDesc t) := by
      simp only [Category.assoc]
    _ = newInl t ≫ topDesc t := by rw [topToObj_objToTop]; simp
    _ = _ := newInl_topDesc t

/-- The canonical natural transformation from the old to the extended diagram. -/
@[expose, implicit_reducible]
noncomputable def oldStages (hc : t.j ∉ d.cells) : d.F ⟶ diagram t where
  app := oldStage t hc
  naturality _ _ φ := oldStage_naturality t hc φ

lemma oldStages_overOriginal (hc : t.j ∉ d.cells) :
    oldStages t hc ≫ comparison t = d.toOriginal := by
  classical
  let _ := d.isIso_of_not_mem t.j t.notMax hc
  ext k
  by_cases hk : k = (Order.succ t.j)
  · subst k
    change oldStage t hc (Order.succ t.j) ≫ toOriginalApp t (Order.succ t.j) = d.toOriginal.app _
    rw [oldStage_terminal t hc, toOriginalApp_top]
    calc
      _ = oldStepInv t hc ≫ (newInl t ≫ topToObj t ≫ (objToTop t ≫ topDesc t)) := by
        simp only [Category.assoc]
      _ = oldStepInv t hc ≫
          (d.toOriginal.app t.j ≫ h.F.map (homOfLE (Order.le_succ t.j))) := by
        rw [newInl_original]
      _ = d.toOriginal.app (Order.succ t.j) := by
        rw [← d.toOriginal.naturality]
        simp [oldStepInv]
  · change oldStage t hc k ≫ toOriginalApp t k = d.toOriginal.app k
    rw [oldStage_of_ne t hc hk, toOriginalApp_of_ne_top t hk]
    simp only [← Category.assoc, oldToObj_objToOld, Category.id_comp]

/-- The target map induced by the old colimit cocone. -/
@[expose, implicit_reducible]
noncomputable def oldTarget (hc : t.j ∉ d.cells) : d.target ⟶ pushout t.attaching t.generator :=
  d.isColimit.desc (Cocone.mk _ (oldStages t hc ≫ incl t))

/-- The canonical cell inclusion into the terminal-cell extension. -/
@[expose, implicit_reducible]
noncomputable def toSubdiagram (hc : t.j ∉ d.cells) : Hom d (subdiagram t) where
  stages := oldStages t hc
  target := oldTarget t hc
  cells := fun _ hmem ↦ Set.mem_insert_of_mem _ hmem
  overOriginal := oldStages_overOriginal t hc
  incl := by
    ext k
    change oldStage t hc k ≫ toTop t k = d.incl.app k ≫ oldTarget t hc
    exact (d.isColimit.fac (Cocone.mk _ (oldStages t hc ≫ incl t)) k).symm
  cellular k hk hc' a := by
    have hkj : k ≠ t.j := by
      intro e
      subst k
      exact hc hc'
    have hk' : k ≠ (Order.succ t.j) := not_terminal_of_not_isMax t hk
    have hs' : Order.succ k ≠ (Order.succ t.j) := succ_ne_top_of_ne t hk' hkj
    change IsPushout (a.attaching ≫ oldStage t hc k) a.generator
      (map t (homOfLE (Order.le_succ k))) (a.inclusion ≫ oldStage t hc (Order.succ k))
    rw [oldStage_of_ne t hc hk', oldStage_of_ne t hc hs']
    exact old_attachment_sub t hk hkj a

@[simp] lemma toSubdiagram_stages (hc : t.j ∉ d.cells) :
    (toSubdiagram t hc).stages = oldStages t hc := rfl

@[simp] lemma toSubdiagram_target (hc : t.j ∉ d.cells) :
    (toSubdiagram t hc).target = oldTarget t hc := rfl

end TerminalCell

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
