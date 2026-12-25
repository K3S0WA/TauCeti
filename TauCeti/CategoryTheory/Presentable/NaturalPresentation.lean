/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Natural presentations of maps between filtered colimits

A map between filtered colimits with presentable source stages can be presented by a natural
transformation after cofinal reindexing. The index category consists of compatible squares from
a source stage to a target stage. This is Simpson's Lemma 8.7.8, stated with chosen colimit
cocones so that no colimit existence or accessibility hypothesis is hidden in the construction.

## References

* C. Simpson, *Homotopy Theory of Higher Categories*, Lemma 8.7.8.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
variable {A B : Type w} [SmallCategory A] [SmallCategory B]
variable {F : A ⥤ C} {G : B ⥤ C} {cF : Cocone F} {cG : Cocone G} (f : cF.pt ⟶ cG.pt)

/-- An index for a natural presentation of `f`: a square from one stage of `F` to one stage of
`G` whose colimit closing square commutes. -/
structure NaturalColimitMapIndex where
  /-- The source index. -/
  left : A
  /-- The target index. -/
  right : B
  /-- The map between the two stages. -/
  hom : F.obj left ⟶ G.obj right
  /-- Compatibility with the given map between the colimits. -/
  w : cF.ι.app left ≫ f = hom ≫ cG.ι.app right

namespace NaturalColimitMapIndex

/-- Construct an index from a stage map and its compatibility equation. -/
abbrev ofMap {i : A} {j : B} (u : F.obj i ⟶ G.obj j)
    (hu : cF.ι.app i ≫ f = u ≫ cG.ι.app j) : NaturalColimitMapIndex f :=
  ⟨i, j, u, hu⟩

variable {f}

/-- A morphism of natural-presentation indices is a pair of index maps making the stage maps
into a commutative square. -/
@[ext]
structure Hom (x y : NaturalColimitMapIndex f) where
  /-- The source index map. -/
  left : x.left ⟶ y.left
  /-- The target index map. -/
  right : x.right ⟶ y.right
  /-- Compatibility with the stage maps. -/
  w : F.map left ≫ y.hom = x.hom ≫ G.map right

instance : Category (NaturalColimitMapIndex f) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp g h := ⟨g.left ≫ h.left, g.right ≫ h.right, by
    simp only [Functor.map_comp, Category.assoc, h.w]
    rw [← Category.assoc, g.w, Category.assoc]⟩
  id_comp := by intros; ext <;> simp
  comp_id := by intros; ext <;> simp
  assoc := by intros; ext <;> simp

/-- The projection to the source indexing category. -/
def source : NaturalColimitMapIndex f ⥤ A where
  obj := left
  map := Hom.left

/-- The projection to the target indexing category. -/
def target : NaturalColimitMapIndex f ⥤ B where
  obj := right
  map := Hom.right

/-- The stage maps assemble into a natural transformation between the reindexed diagrams. -/
def transformation : source (f := f) ⋙ F ⟶ target (f := f) ⋙ G where
  app := hom
  naturality _ _ h := Hom.w h

/-- The components of the natural transformation recover the defining compatibility equation. -/
lemma w_transformation (x : NaturalColimitMapIndex f) :
    cF.ι.app ((source (f := f)).obj x) ≫ f =
      (transformation (f := f)).app x ≫ cG.ι.app ((target (f := f)).obj x) := x.w

section Presentable

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]
variable [IsCardinalFiltered B κ]
variable (hcF : IsColimit cF) (hcG : IsColimit cG)
variable [∀ i, IsCardinalPresentable (F.obj i) κ]

include κ hcG

/-- Every source stage occurs, with an identity source projection, in a presentation index. -/
lemma exists_index (i : A) :
    ∃ x : NaturalColimitMapIndex f, Nonempty (i ⟶ (source (f := f)).obj x) := by
  obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (cF.ι.app i ≫ f)
  exact ⟨ofMap f u hu.symm, ⟨𝟙 i⟩⟩

/-- Extend an index along prescribed source and target maps, enlarging the target once more to
make the extension commute. -/
lemma exists_extension (x : NaturalColimitMapIndex f) {i : A} {j : B}
    (l : x.left ⟶ i) (r : x.right ⟶ j) :
    ∃ (j' : B) (u : F.obj i ⟶ G.obj j') (hu : cF.ι.app i ≫ f = u ≫ cG.ι.app j')
      (b : j ⟶ j') (h : x ⟶ ofMap f u hu), h.left = l ∧ h.right = r ≫ b := by
  obtain ⟨j₁, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (cF.ι.app i ≫ f)
  have hab : (F.map l ≫ u) ≫ cG.ι.app j₁ = (x.hom ≫ G.map r) ≫ cG.ι.app j := by
    calc
      _ = F.map l ≫ (u ≫ cG.ι.app j₁) := Category.assoc _ _ _
      _ = F.map l ≫ (cF.ι.app i ≫ f) := by rw [hu]
      _ = (F.map l ≫ cF.ι.app i) ≫ f := (Category.assoc _ _ _).symm
      _ = cF.ι.app x.left ≫ f := by rw [cF.w]
      _ = x.hom ≫ cG.ι.app x.right := x.w
      _ = x.hom ≫ (G.map r ≫ cG.ι.app j) := by rw [cG.w]
      _ = (x.hom ≫ G.map r) ≫ cG.ι.app j := (Category.assoc _ _ _).symm
  obtain ⟨j₂, a, b, hab'⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hcG
    (F.map l ≫ u) (x.hom ≫ G.map r) hab
  have hu' : cF.ι.app i ≫ f = (u ≫ G.map a) ≫ cG.ι.app j₂ := by
    calc
      _ = u ≫ cG.ι.app j₁ := hu.symm
      _ = u ≫ (G.map a ≫ cG.ι.app j₂) := by rw [cG.w]
      _ = (u ≫ G.map a) ≫ cG.ι.app j₂ := (Category.assoc _ _ _).symm
  have hy : F.map l ≫ (u ≫ G.map a) = x.hom ≫ G.map (r ≫ b) := by
    simpa only [Functor.map_comp, Category.assoc] using hab'
  exact ⟨j₂, u ≫ G.map a, hu', b, ⟨l, r ≫ b, hy⟩, rfl, rfl⟩


section Filtered

variable [IsCardinalFiltered A κ]

/-- A small family of presentation indices has a common upper bound. -/
lemma exists_common {ι : Type w} (x : ι → NaturalColimitMapIndex f)
    (hι : HasCardinalLT ι κ) :
    ∃ y : NaturalColimitMapIndex f, ∀ a, Nonempty (x a ⟶ y) := by
  obtain ⟨i, ⟨s⟩⟩ := IsCardinalFiltered.exists_max (fun a ↦ (x a).left) hι
  obtain ⟨j₀, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcG (cF.ι.app i ≫ f)
  have hcomp (a : ι) : (x a).hom ≫ cG.ι.app (x a).right =
      (F.map (s a) ≫ u) ≫ cG.ι.app j₀ := by
    calc
      _ = cF.ι.app (x a).left ≫ f := (x a).w.symm
      _ = (F.map (s a) ≫ cF.ι.app i) ≫ f := by rw [cF.w]
      _ = F.map (s a) ≫ (cF.ι.app i ≫ f) := Category.assoc _ _ _
      _ = F.map (s a) ≫ (u ≫ cG.ι.app j₀) := by rw [hu]
      _ = (F.map (s a) ≫ u) ≫ cG.ι.app j₀ := (Category.assoc _ _ _).symm
  choose j₁ t v ht using fun a ↦ IsCardinalPresentable.exists_eq_of_isColimit κ hcG
    (x a).hom (F.map (s a) ≫ u) (hcomp a)
  obtain ⟨j, b, c, hb⟩ := IsCardinalFiltered.wideSpan v hι
  have hu' : cF.ι.app i ≫ f = (u ≫ G.map c) ≫ cG.ι.app j := by
    calc
      _ = u ≫ cG.ι.app j₀ := hu.symm
      _ = u ≫ (G.map c ≫ cG.ι.app j) := by rw [cG.w]
      _ = (u ≫ G.map c) ≫ cG.ι.app j := (Category.assoc _ _ _).symm
  refine ⟨ofMap f (u ≫ G.map c) hu', fun a ↦ ⟨{
    left := s a
    right := t a ≫ b a
    w := ?_ }⟩⟩
  simpa only [← Functor.map_comp, Category.assoc, hb a] using
    (congrArg (fun q ↦ q ≫ G.map (b a)) (ht a)).symm

/-- A small parallel family of presentation-index morphisms can be coequalized. -/
lemma exists_coeq {ι : Type w} {x y : NaturalColimitMapIndex f}
    (g : ι → (x ⟶ y)) (hι : HasCardinalLT ι κ) (hι' : Nonempty ι) :
    ∃ (z : NaturalColimitMapIndex f) (h : y ⟶ z) (b : x ⟶ z), ∀ a, g a ≫ h = b := by
  let _ := hι'
  let l := IsCardinalFiltered.coeqHom (fun a ↦ (g a).left) hι
  let r := IsCardinalFiltered.coeqHom (fun a ↦ (g a).right) hι
  obtain ⟨j', u, hu, b, h, hl, hr⟩ := exists_extension κ hcG y l r
  let z := ofMap f u hu
  refine ⟨z, h, g (Classical.arbitrary ι) ≫ h, fun a ↦ ?_⟩
  apply Hom.ext
  · change (g a).left ≫ h.left = (g (Classical.arbitrary ι)).left ≫ h.left
    simp only [hl, l]
    exact (IsCardinalFiltered.coeq_condition (fun a ↦ (g a).left) hι a).trans
      (IsCardinalFiltered.coeq_condition (fun a ↦ (g a).left) hι
        (Classical.arbitrary ι)).symm
  · change (g a).right ≫ h.right = (g (Classical.arbitrary ι)).right ≫ h.right
    simp only [hr, r, ← Category.assoc]
    exact congrArg (fun q ↦ q ≫ b)
      ((IsCardinalFiltered.coeq_condition (fun a ↦ (g a).right) hι a).trans
        (IsCardinalFiltered.coeq_condition (fun a ↦ (g a).right) hι
          (Classical.arbitrary ι)).symm)

lemma isCardinalFiltered_naturalColimitMapIndex :
    IsCardinalFiltered (NaturalColimitMapIndex f) κ := by
  rw [isCardinalFiltered_iff']
  refine ⟨?_, ?_⟩
  · intro ι x hι
    exact exists_common κ hcG x hι
  · intro ι j k g hι hι'
    exact exists_coeq κ hcG g hι hι'

lemma final_source : (source (f := f)).Final := by
  let _ : IsCardinalFiltered (NaturalColimitMapIndex f) κ :=
    isCardinalFiltered_naturalColimitMapIndex κ hcG
  let _ : IsFiltered A := isFiltered_of_isCardinalFiltered A κ
  let _ : IsFiltered (NaturalColimitMapIndex f) :=
    isFiltered_of_isCardinalFiltered (NaturalColimitMapIndex f) κ
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨exists_index κ hcG, fun {i} {x} s s' ↦ ?_⟩
  obtain ⟨j, u, hu, b, h, hl, _hr⟩ :=
    exists_extension κ hcG x (IsFiltered.coeqHom s s') (𝟙 x.right)
  refine ⟨ofMap f u hu, h, ?_⟩
  change s ≫ h.left = s' ≫ h.left
  rw [hl, IsFiltered.coeq_condition]

lemma final_target : (target (f := f)).Final := by
  let _ : IsCardinalFiltered (NaturalColimitMapIndex f) κ :=
    isCardinalFiltered_naturalColimitMapIndex κ hcG
  let _ : IsFiltered B := isFiltered_of_isCardinalFiltered B κ
  let _ : IsFiltered (NaturalColimitMapIndex f) :=
    isFiltered_of_isCardinalFiltered (NaturalColimitMapIndex f) κ
  rw [Functor.final_iff_of_isFiltered]
  constructor
  · intro j
    let _ : Nonempty A := IsCardinalFiltered.nonempty A κ
    obtain ⟨j', a, u, hu⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ hcG
      (cF.ι.app (Classical.arbitrary A) ≫ f) j
    exact ⟨ofMap f u hu.symm, ⟨a⟩⟩
  · intro j x s s'
    obtain ⟨j', u, hu, b, h, _hl, hr⟩ :=
      exists_extension κ hcG x (𝟙 x.left) (IsFiltered.coeqHom s s')
    refine ⟨ofMap f u hu, h, ?_⟩
    change s ≫ h.right = s' ≫ h.right
    rw [hr]
    exact IsFiltered.coeq_condition_assoc s s' b

end Filtered

end Presentable

/-- Simpson's Lemma 8.7.8: a map between filtered colimits with presentable source stages has a
natural presentation after cofinal reindexing of both diagrams. -/
theorem exists_naturalColimitPresentation (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered A κ] [IsCardinalFiltered B κ]
    (_hcF : IsColimit cF) (hcG : IsColimit cG)
    [∀ i, IsCardinalPresentable (F.obj i) κ] :
    ∃ (ψ : Type (max w v)) (_ : Category.{w} ψ) (_ : IsCardinalFiltered ψ κ)
      (p : ψ ⥤ A) (q : ψ ⥤ B) (_ : p.Final) (_ : q.Final) (τ : p ⋙ F ⟶ q ⋙ G),
      ∀ x, cF.ι.app (p.obj x) ≫ f = τ.app x ≫ cG.ι.app (q.obj x) := by
  let _ : IsCardinalFiltered (NaturalColimitMapIndex f) κ :=
    isCardinalFiltered_naturalColimitMapIndex κ hcG
  let _ : (source (f := f)).Final := final_source κ hcG
  let _ : (target (f := f)).Final := final_target κ hcG
  exact ⟨NaturalColimitMapIndex f, inferInstance, inferInstance, source, target,
    inferInstance, inferInstance, transformation, w_transformation⟩

end NaturalColimitMapIndex

end CategoryTheory.Limits
