/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Reindexing
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-!
# Staged colimits and unions of selected-cell diagrams

A family of subcell diagrams has stage functors with values in the original presentation. Its
union is computed by colimits at each stage. The generic staged-colimit construction is used both
for the whole well-order and for every limit prefix. At a selected cell, finality of an
under-category in a filtered family reduces the required pushout to colimits of selected cells.
No exhaustion or small-subcomplex filteredness theorem is asserted.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wK w v u

namespace Staged

variable {C : Type u} [Category.{v} C]
variable {α : Type wα} [Category.{wα} α] {K : Type wK} [Category.{wK} K]
variable [HasColimitsOfShape α C]

/-- A natural family of diagrams with chosen colimit cocones. -/
structure Data (α : Type wα) [Category.{wα} α] (K : Type wK) [Category.{wK} K]
    (C : Type u) [Category.{v} C] where
  /-- The family of diagrams. -/
  diagram : α ⥤ K ⥤ C
  /-- The family of colimit points. -/
  target : α ⥤ C
  /-- The cocone on each member. -/
  incl : ∀ a, diagram.obj a ⟶ (Functor.const K).obj (target.obj a)
  /-- The cocones are natural in the member. -/
  incl_naturality : ∀ {a b} (u : a ⟶ b), diagram.map u ≫ incl b =
    incl a ≫ (Functor.const K).map (target.map u)
  /-- Each member cocone is a colimit. -/
  isColimit : ∀ a, IsColimit (Cocone.mk (target.obj a) (incl a))

variable (d : Data α K C)

/-- The stage diagram before taking its colimit. -/
@[expose, implicit_reducible]
def stage (j : K) : α ⥤ C := d.diagram.flip.obj j

/-- The diagram obtained by taking colimits at every stage. -/
@[expose, implicit_reducible]
noncomputable def diagramColimit : K ⥤ C := d.diagram.flip ⋙ colim

/-- The legs of the staged cocone before taking colimits over the family. -/
@[expose, implicit_reducible]
noncomputable def inclApp (j : K) : colimit (stage d j) ⟶ colimit d.target :=
  colimit.desc (stage d j)
    { pt := colimit d.target
      ι :=
        { app a := (d.incl a).app j ≫ colimit.ι d.target a
          naturality a b u := by
            have hu := NatTrans.congr_app (d.incl_naturality u) j
            change (d.diagram.map u).app j ≫ (d.incl b).app j =
              (d.incl a).app j ≫ d.target.map u at hu
            have h : (d.diagram.map u).app j ≫ (d.incl b).app j ≫ colimit.ι d.target b =
                (d.incl a).app j ≫ colimit.ι d.target a := by
              rw [← Category.assoc, hu, Category.assoc, colimit.w]
            simpa [stage, Category.assoc] using h } }

/-- The natural cocone on the staged colimit diagram. -/
@[expose, implicit_reducible]
noncomputable def incl : diagramColimit d ⟶ (Functor.const K).obj (colimit d.target) where
  app j := inclApp d j
  naturality j k φ := by
    apply colimit.hom_ext
    intro a
    simp [diagramColimit, inclApp, stage]

/-- The cocone on one member induced by a cocone on the staged colimit. -/
@[expose, implicit_reducible]
noncomputable def fiberCocone (a : α) (s : Cocone (diagramColimit d)) :
    Cocone (d.diagram.obj a) where
  pt := s.pt
  ι :=
    { app j := colimit.ι (stage d j) a ≫ s.ι.app j
      naturality j k φ := by
        have hs : (diagramColimit d).map φ ≫ s.ι.app k = s.ι.app j := by
          simp
        have h := congrArg (fun q => colimit.ι (stage d j) a ≫ q) hs
        simpa [diagramColimit, stage, Category.assoc] using h }

/-- The cocone of memberwise colimit maps induced by a cocone on the staged colimit. -/
@[expose, implicit_reducible]
noncomputable def descCocone (s : Cocone (diagramColimit d)) : Cocone d.target where
  pt := s.pt
  ι :=
    { app a := (d.isColimit a).desc (fiberCocone d a s)
      naturality a b u := by
        apply (d.isColimit a).hom_ext
        intro j
        have hu := NatTrans.congr_app (d.incl_naturality u) j
        change (d.diagram.map u).app j ≫ (d.incl b).app j =
          (d.incl a).app j ≫ d.target.map u at hu
        have hb := (d.isColimit b).fac (fiberCocone d b s) j
        have ha := (d.isColimit a).fac (fiberCocone d a s) j
        simp only [Functor.const_obj_map]
        calc
          (d.incl a).app j ≫ d.target.map u ≫ (d.isColimit b).desc (fiberCocone d b s) =
              (d.diagram.map u).app j ≫ (d.incl b).app j ≫
                (d.isColimit b).desc (fiberCocone d b s) := by
            rw [← Category.assoc, ← hu, Category.assoc]
          _ = (d.diagram.map u).app j ≫ (fiberCocone d b s).ι.app j := by rw [hb]
          _ = (fiberCocone d a s).ι.app j := by
            change (d.diagram.map u).app j ≫
              (colimit.ι (stage d j) b ≫ s.ι.app j) = colimit.ι (stage d j) a ≫ s.ι.app j
            have hw : (d.diagram.map u).app j ≫ colimit.ι (stage d j) b =
                colimit.ι (stage d j) a := by
              simpa [stage] using colimit.w (stage d j) u
            rw [← Category.assoc, hw]
          _ = (d.incl a).app j ≫ (d.isColimit a).desc (fiberCocone d a s) := ha.symm
          _ = (d.incl a).app j ≫ (d.isColimit a).desc (fiberCocone d a s) ≫ 𝟙 _ := by simp }

/-- Colimits of a natural family of colimits are computed stagewise. -/
noncomputable def isColimit : IsColimit (Cocone.mk (colimit d.target) (Staged.incl d)) where
  desc s := (colimit.desc d.target (descCocone d s) : colimit d.target ⟶ s.pt)
  fac s j := by
    apply colimit.hom_ext
    intro a
    change colimit.ι (stage d j) a ≫ inclApp d j ≫
      colimit.desc d.target (descCocone d s) = colimit.ι (stage d j) a ≫ s.ι.app j
    rw [← Category.assoc, inclApp, colimit.ι_desc]
    change ((d.incl a).app j ≫ colimit.ι d.target a) ≫
      colimit.desc d.target (descCocone d s) = colimit.ι (stage d j) a ≫ s.ι.app j
    rw [Category.assoc, colimit.ι_desc]
    exact (d.isColimit a).fac (fiberCocone d a s) j
  uniq s m hm := by
    apply colimit.hom_ext
    intro a
    apply (d.isColimit a).hom_ext
    intro j
    have hj := hm j
    rw [colimit.ι_desc]
    change (d.incl a).app j ≫ colimit.ι d.target a ≫ m =
      (d.incl a).app j ≫ (d.isColimit a).desc (fiberCocone d a s)
    rw [(d.isColimit a).fac]
    change (d.incl a).app j ≫ colimit.ι d.target a ≫ m =
      colimit.ι (stage d j) a ≫ s.ι.app j
    have h := congrArg (fun q => colimit.ι (stage d j) a ≫ q) hj
    have hi : colimit.ι (stage d j) a ≫ (Staged.incl d).app j =
        (d.incl a).app j ≫ colimit.ι d.target a := by
      simp [Staged.incl, inclApp]
    rw [← Category.assoc, hi] at h
    simpa only [Category.assoc] using h

/-- Computation of a staged-colimit descent on one member. -/
lemma isColimit_desc_fiber (s : Cocone (diagramColimit d)) (a : α) (j : K) :
    colimit.ι (stage d j) a ≫ (Staged.incl d).app j ≫ (Staged.isColimit d).desc s =
      colimit.ι (stage d j) a ≫ s.ι.app j := by
  exact congrArg (fun q => colimit.ι (stage d j) a ≫ q) ((Staged.isColimit d).fac s j)

end Staged


namespace Attachment

variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {K : Type wK} [Preorder K] {F F' G : K ⥤ C} {τ : F ⟶ G} {τ' : F' ⟶ G}
variable {j j' : K} {φ : j ⟶ j'}

/-- Map an attachment along a natural transformation, using one new subdiagram pushout square. -/
def map (a : Attachment (I := I) τ φ) (η : F ⟶ F') (comm : η ≫ τ' = τ)
    (sub : IsPushout (a.attaching ≫ η.app j) a.generator (F'.map φ)
      (a.inclusion ≫ η.app j')) : Attachment (I := I) τ' φ where
  A := a.A
  B := a.B
  generator := a.generator
  attaching := a.attaching ≫ η.app j
  inclusion := a.inclusion ≫ η.app j'
  generator_mem := a.generator_mem
  sub := sub
  original := by
    simpa only [Category.assoc, ← NatTrans.comp_app, comm] using a.original

end Attachment

universe wJ

variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- A cell-set monotone map of subcell diagrams, coherently transporting every attachment
witness at each selected cell. -/
@[ext]
structure Hom (d e : SubcellDiagram h) where
  /-- The natural transformation on stages. -/
  stages : d.F ⟶ e.F
  /-- The map on targets. -/
  target : d.target ⟶ e.target
  /-- Selection is monotone. -/
  cells : d.cells ⊆ e.cells
  /-- The stage map is over the original presentation. -/
  overOriginal : stages ≫ e.toOriginal = d.toOriginal
  /-- The target map is compatible with the colimit cocones. -/
  incl : stages ≫ e.incl = d.incl ≫ (Functor.const J).map target
  /-- Every attachment witness transports to the target subdiagram. -/
  cellular : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells) (a : Attachment (I := I) d.toOriginal
    (homOfLE (Order.le_succ j))), IsPushout (a.attaching ≫ stages.app j) a.generator
      (e.F.map (homOfLE (Order.le_succ j))) (a.inclusion ≫ stages.app (Order.succ j))

namespace Hom

/-- The identity subcell map. -/
@[expose, implicit_reducible]
def id (d : SubcellDiagram h) : Hom d d where
  stages := 𝟙 _
  target := 𝟙 _
  cells := fun _ h ↦ h
  overOriginal := Category.id_comp _
  incl := by simp
  cellular j _hj _hc a := by simpa using a.sub

/-- Composition of subcell maps. -/
@[expose, implicit_reducible]
def comp {d e g : SubcellDiagram h} (m : Hom d e) (n : Hom e g) : Hom d g where
  stages := m.stages ≫ n.stages
  target := m.target ≫ n.target
  cells := fun _ h ↦ n.cells (m.cells h)
  overOriginal := by simp only [Category.assoc, n.overOriginal, m.overOriginal]
  incl := by
    calc
      (m.stages ≫ n.stages) ≫ g.incl = m.stages ≫ n.stages ≫ g.incl := Category.assoc _ _ _
      _ = m.stages ≫ (e.incl ≫ (Functor.const J).map n.target) := by rw [n.incl]
      _ = (m.stages ≫ e.incl) ≫ (Functor.const J).map n.target := (Category.assoc _ _ _).symm
      _ = (d.incl ≫ (Functor.const J).map m.target) ≫ (Functor.const J).map n.target := by
        rw [m.incl]
      _ = d.incl ≫ (Functor.const J).map (m.target ≫ n.target) := by simp
  cellular j hj hc a := by
    let a' := a.map m.stages m.overOriginal (m.cellular j hj hc a)
    simpa [a', Attachment.map, Category.assoc] using n.cellular j hj (m.cells hc) a'

end Hom

instance : Category (SubcellDiagram h) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by intros; ext <;> simp [Hom.id, Hom.comp]
  comp_id := by intros; ext <;> simp [Hom.id, Hom.comp]
  assoc := by intros; ext <;> simp [Hom.comp, Category.assoc]

/-- Composition of subcell maps computes on stages. -/
lemma Hom.comp_stages {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).stages = m.stages ≫ n.stages := rfl

/-- Composition of subcell maps computes on targets. -/
lemma Hom.comp_target {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).target = m.target ≫ n.target := rfl

/-- Identity subcell maps compute on stages. -/
lemma Hom.id_stages (d : SubcellDiagram h) : (𝟙 d : Hom d d).stages = 𝟙 d.F := rfl

/-- Identity subcell maps compute on targets. -/
lemma Hom.id_target (d : SubcellDiagram h) : (𝟙 d : Hom d d).target = 𝟙 d.target := rfl

/-- The underlying stage-diagram functor on the category of subcell diagrams. -/
@[expose, implicit_reducible]
def forget : SubcellDiagram h ⥤ (J ⥤ C) where
  obj d := d.F
  map m := m.stages

/-- The target functor on the category of subcell diagrams. -/
@[expose, implicit_reducible]
def targets : SubcellDiagram h ⥤ C where
  obj d := d.target
  map m := m.target

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C]

/-- The whole-order staged-colimit data of a family of subcell diagrams. -/
@[expose, implicit_reducible]
def stagedData (D : α ⥤ SubcellDiagram h) : Staged.Data α J C where
  diagram := D ⋙ forget
  target := D ⋙ targets
  incl a := (D.obj a).incl
  incl_naturality u := (D.map u).incl
  isColimit a := (D.obj a).isColimit

/-- The cocone from one stage of a family to the corresponding original stage. -/
@[expose, implicit_reducible]
noncomputable def originalCocone (D : α ⥤ SubcellDiagram h) (j : J) :
    Cocone (Staged.stage (stagedData D) j) where
  pt := h.F.obj j
  ι :=
    { app a := (D.obj a).toOriginal.app j
      naturality a b u := by
        have hu := NatTrans.congr_app (D.map u).overOriginal j
        simpa [Staged.stage, stagedData, forget] using hu }

/-- Maps from the staged union to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def unionToOriginal (D : α ⥤ SubcellDiagram h) :
    Staged.diagramColimit (stagedData D) ⟶ h.F where
  app j := colimit.desc _ (originalCocone D j)
  naturality j k φ := by
    apply colimit.hom_ext
    intro a
    simp [Staged.diagramColimit, Staged.stage, originalCocone,
]

/-- Computation of an original-map leg on one family member. -/
lemma unionToOriginal_ι (D : α ⥤ SubcellDiagram h) (j : J) (a : α) :
    colimit.ι (Staged.stage (stagedData D) j) a ≫ (unionToOriginal D).app j =
      (D.obj a).toOriginal.app j := by
  simp [unionToOriginal, originalCocone]


/-- The cells selected by at least one member of a family. -/
@[expose]
def unionCells (D : α ⥤ SubcellDiagram h) : Set J := {j | ∃ a, j ∈ (D.obj a).cells}

omit [HasColimitsOfSize.{wα, wα} C] in
/-- Introduction and elimination for union selection. -/
lemma mem_unionCells {D : α ⥤ SubcellDiagram h} {j : J} :
    j ∈ unionCells D ↔ ∃ a, j ∈ (D.obj a).cells := Iff.rfl

/-- The staged data on a strict prefix, with targets given by the stages at the limit. -/
@[expose, implicit_reducible]
noncomputable def prefixData (D : α ⥤ SubcellDiagram h) (m : J)
    (hm : Order.IsSuccLimit m) :
    Staged.Data α (Set.Iio m) C where
  diagram := D ⋙ forget ⋙
    (Functor.whiskeringLeft _ _ _).obj (Set.principalSegIio m).monotone.functor
  target := D ⋙ forget ⋙ (evaluation J C).obj m
  incl a := ((Set.principalSegIio m).cocone (D.obj a).F).ι
  incl_naturality u := by
    ext q
    simp [forget]
  isColimit a := (D.obj a).F.isColimitOfIsWellOrderContinuous m hm

/-- Unselected transitions are isomorphisms after any staged union. -/
lemma union_isIso_of_not_mem (D : α ⥤ SubcellDiagram h) (j : J) (hj : ¬IsMax j)
    (hc : j ∉ unionCells D) : IsIso ((Staged.diagramColimit (stagedData D)).map
      (homOfLE (Order.le_succ j))) := by
  let τ := (stagedData D).diagram.flip.map (homOfLE (Order.le_succ j))
  have hτ : ∀ a, IsIso (τ.app a) := by
    intro a
    exact (D.obj a).isIso_of_not_mem j hj (fun ha ↦ hc ⟨a, ha⟩)
  let _ : IsIso τ := NatIso.isIso_of_isIso_app τ
  change IsIso (colim.map τ)
  infer_instance


variable [IsFiltered α]

/-- The attaching map induced by a selected member at one stage of the union. -/
@[expose, implicit_reducible]
noncomputable def unionAttaching (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) :
    ((D.obj a₀).attachment j hj hc).A ⟶
      colimit (Staged.stage (stagedData D) j) :=
  ((D.obj a₀).attachment j hj hc).attaching ≫ colimit.ι (Staged.stage (stagedData D) j) a₀

/-- The generator inclusion induced by a selected member at the next union stage. -/
@[expose, implicit_reducible]
noncomputable def unionInclusion (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) :
    ((D.obj a₀).attachment j hj hc).B ⟶
      colimit (Staged.stage (stagedData D) (Order.succ j)) :=
  ((D.obj a₀).attachment j hj hc).inclusion ≫
    colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀

/-- The square on the under-category of a selected family member. -/
@[expose, implicit_reducible]
noncomputable def underSquare (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) : Square (Under a₀ ⥤ C) := by
  let a := (D.obj a₀).attachment j hj hc
  let E := Under.forget a₀
  let X := E ⋙ Staged.stage (stagedData D) j
  let P := E ⋙ Staged.stage (stagedData D) (Order.succ j)
  let attach : (Functor.const (Under a₀)).obj a.A ⟶ X :=
    { app b := a.attaching ≫ (D.map b.hom).stages.app j
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        have hu : (D.map b.hom ≫ D.map u.right).stages.app j =
            (D.map b.hom).stages.app j ≫ (D.map u.right).stages.app j := by rfl
        have h := congrArg (fun q => a.attaching ≫ q) hu
        simpa [X, E, Staged.stage, stagedData, forget, Category.assoc] using h }
  let incl : (Functor.const (Under a₀)).obj a.B ⟶ P :=
    { app b := a.inclusion ≫ (D.map b.hom).stages.app (Order.succ j)
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        have hu : (D.map b.hom ≫ D.map u.right).stages.app (Order.succ j) =
            (D.map b.hom).stages.app (Order.succ j) ≫
              (D.map u.right).stages.app (Order.succ j) := by rfl
        have h := congrArg (fun q => a.inclusion ≫ q) hu
        simpa [P, E, Staged.stage, stagedData, forget, Category.assoc] using h }
  let step : X ⟶ P :=
    { app b := (D.obj b.right).F.map (homOfLE (Order.le_succ j))
      naturality b c u := by simp [X, P, E, Staged.stage, stagedData, forget] }
  exact
    { f₁₂ := attach
      f₁₃ := (Functor.const (Under a₀)).map a.generator
      f₂₄ := step
      f₃₄ := incl
      fac := by
        ext b
        exact ((D.map b.hom).cellular j hj hc a).w }

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- The under-category square is a pointwise selected-cell pushout. -/
lemma underSquare_isPushout (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) : (underSquare D hj a₀ hc).IsPushout := by
  apply IsPushout.of_forall_isPushout_app
  intro b
  exact (D.map b.hom).cellular j hj hc ((D.obj a₀).attachment j hj hc)

/-- A selected cell is a pushout after a filtered staged union. -/
lemma union_isPushout (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) :
    IsPushout (unionAttaching D hj a₀ hc) ((D.obj a₀).attachment j hj hc).generator
      ((Staged.diagramColimit (stagedData D)).map (homOfLE (Order.le_succ j)))
      (unionInclusion D hj a₀ hc) := by
  let X := (Under.forget a₀) ⋙ Staged.stage (stagedData D) j
  let P := (Under.forget a₀) ⋙ Staged.stage (stagedData D) (Order.succ j)
  have sq : IsPushout (underSquare D hj a₀ hc).f₁₂ (underSquare D hj a₀ hc).f₁₃
      (underSquare D hj a₀ hc).f₂₄ (underSquare D hj a₀ hc).f₃₄ :=
    underSquare_isPushout D hj a₀ hc
  let _ : IsConnected (Under a₀) := isConnected_of_isInitial _ (Under.mkIdInitial (X := a₀))
  let eA : colimit ((Functor.const (Under a₀)).obj ((D.obj a₀).attachment j hj hc).A) ≅
      ((D.obj a₀).attachment j hj hc).A :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ _)
  let eB : colimit ((Functor.const (Under a₀)).obj ((D.obj a₀).attachment j hj hc).B) ≅
      ((D.obj a₀).attachment j hj hc).B :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ _)
  let eX : colimit X ≅ colimit (Staged.stage (stagedData D) j) :=
    Functor.Final.colimitIso (Under.forget a₀) _
  let eP : colimit P ≅ colimit (Staged.stage (stagedData D) (Order.succ j)) :=
    Functor.Final.colimitIso (Under.forget a₀) _
  apply (sq.map (colim : ((Under a₀) ⥤ C) ⥤ C)).of_iso eA eX eB eP
  · apply colimit.hom_ext; intro b
    simp [underSquare, eA, eX, unionAttaching, Category.assoc]
    have hw : (D.map b.hom).stages.app j ≫ colimit.ι (Staged.stage (stagedData D) j) b.right =
        colimit.ι (Staged.stage (stagedData D) j) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) j) b.hom
    simp only [hw]
  · apply colimit.hom_ext; intro b
    have hb : colimit.ι
        ((Functor.const (Under a₀)).obj ((D.obj a₀).attachment j hj hc).B) b ≫
        eB.hom = 𝟙 _ := by
      simp [eB]
    simp [underSquare, eA, hb]
  · apply colimit.hom_ext; intro b
    simp [underSquare, eX, eP, Staged.diagramColimit, Staged.stage,
      stagedData, forget]
  · apply colimit.hom_ext; intro b
    simp [underSquare, eB, eP, unionInclusion, Category.assoc]
    have hw : (D.map b.hom).stages.app (Order.succ j) ≫
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) b.right =
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) (Order.succ j)) b.hom
    simp only [hw]

omit [IsFiltered α] in
/-- The original attaching square of a selected union cell is the witnessing member's square. -/
lemma union_original (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) :
    IsPushout (unionAttaching D hj a₀ hc ≫ (unionToOriginal D).app j)
      ((D.obj a₀).attachment j hj hc).generator (h.F.map (homOfLE (Order.le_succ j)))
      (unionInclusion D hj a₀ hc ≫ (unionToOriginal D).app (Order.succ j)) := by
  simpa [unionAttaching, unionInclusion, Category.assoc, unionToOriginal_ι] using
    ((D.obj a₀).attachment j hj hc).original

/-- The packaged attachment of a selected cell in a filtered union. -/
@[expose, implicit_reducible]
noncomputable def unionAttachment (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells) :
    Attachment (I := I) (unionToOriginal D) (homOfLE (Order.le_succ j)) where
  A := ((D.obj a₀).attachment j hj hc).A
  B := ((D.obj a₀).attachment j hj hc).B
  generator := ((D.obj a₀).attachment j hj hc).generator
  attaching := unionAttaching D hj a₀ hc
  inclusion := unionInclusion D hj a₀ hc
  generator_mem := ((D.obj a₀).attachment j hj hc).generator_mem
  sub := union_isPushout D hj a₀ hc
  original := union_original D hj a₀ hc

/-- The filtered colimit of a family of selected-cell subdiagrams, computed stagewise. -/
@[expose, implicit_reducible]
noncomputable def union (D : α ⥤ SubcellDiagram h) : SubcellDiagram h where
  cells := unionCells D
  F := Staged.diagramColimit (stagedData D)
  toOriginal := unionToOriginal D
  isWellOrderContinuous := ⟨fun m hm ↦ ⟨Staged.isColimit (prefixData D m hm)⟩⟩
  target := colimit (D ⋙ targets)
  incl := Staged.incl (stagedData D)
  isColimit := Staged.isColimit (stagedData D)
  cellular j hj hc := by
    obtain ⟨a, ha⟩ := hc
    let x := unionAttachment D hj a ha
    exact ⟨x.A, x.B, x.generator, x.attaching, x.inclusion, x.generator_mem, x.sub, x.original⟩
  isIso_of_not_mem := union_isIso_of_not_mem D

/-- Union selection computes by membership in some member. -/
@[simp] lemma union_cells (D : α ⥤ SubcellDiagram h) : (union D).cells = unionCells D := rfl

/-- Objects of a filtered union compute as colimits of member stages. -/
@[simp] lemma union_obj (D : α ⥤ SubcellDiagram h) (j : J) :
    (union D).F.obj j = colimit (Staged.stage (stagedData D) j) := rfl

/-- Maps of a filtered union compute by the colimit functor. -/
@[simp] lemma union_map (D : α ⥤ SubcellDiagram h) {j k : J} (φ : j ⟶ k) :
    (union D).F.map φ = colim.map ((stagedData D).diagram.flip.map φ) := rfl

/-- Union cocone legs compute through the staged cocone. -/
@[simp] lemma union_incl_app (D : α ⥤ SubcellDiagram h) (j : J) :
    (union D).incl.app j = Staged.inclApp (stagedData D) j := rfl

/-- Union arrows are actual cell composites by the accepted flattening theorem. -/
lemma arrow_union_mem (D : α ⥤ SubcellDiagram h) :
    transfiniteCompositions.{wJ} (pushouts I) (union D).arrow := (union D).arrow_mem

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
