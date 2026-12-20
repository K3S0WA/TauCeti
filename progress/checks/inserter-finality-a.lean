/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Inserter.Accessible

import all Mathlib.CategoryTheory.Inserter.Accessible
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The canonical presentable diagram of an inserter

Under the hypotheses of Positselski's pentagon lemma, the category of
κ-presentable-underlying inserters over a fixed inserter is κ-filtered. Its
projection to the canonical diagram of κ-presentable objects below the
underlying object is final.

## References

* L. Positselski, *Notes on limits of accessible categories*, Propositions 4.3--4.4.
-/

@[expose] public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L} (κ : Cardinal.{w})
    [Fact κ.IsRegular]

/-- The projection from presentable-underlying inserters over `E` to presentable
objects over `E.obj`. -/
def presentableProjection (E : Inserter F G) :
    CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E ⥤
      CostructuredArrow (isCardinalPresentable K κ).ι E.obj where
  obj X := CostructuredArrow.mk
    (Y := (⟨X.left.obj.obj, X.left.property⟩ : (isCardinalPresentable K κ).FullSubcategory))
    X.hom.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.hom) (by
    have h := congrArg (fun q ↦ q.hom)
      (ObjectProperty.CostructuredArrow.left_hom_comp_hom f)
    exact h)

@[simp]
lemma presentableProjection_obj_hom {E : Inserter F G}
    (X : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :
    ((presentableProjection κ E).obj X).hom = X.hom.hom :=
  rfl

@[simp]
lemma presentableProjection_map_left_hom {E : Inserter F G}
    {X Y : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E} (f : X ⟶ Y) :
    ((presentableProjection κ E).map f).left.hom = f.left.hom.hom :=
  rfl


section CommonPentagon

variable [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ]

private lemma exists_common_pentagon {ι : Type w} (hι : HasCardinalLT ι κ)
    (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (X i).left.obj.obj ⟶ T.left.obj)
    (hf : ∀ i, f i ≫ T.hom = (X i).hom.hom) :
    ∃ (T' : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (u : T ⟶ T')
      (σ : F.obj T.left.obj ⟶ G.obj T'.left.obj),
      σ ≫ G.map T'.hom = F.map T.hom ≫ E.hom ∧
      ∀ i, (X i).left.obj.hom ≫ G.map (f i) ≫ G.map u.left.hom = F.map (f i) ≫ σ := by
  let O₀ := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hK := O₀.ι.denseAt E.obj
  have : PreservesColimitsOfShape (CostructuredArrow O₀.ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hG := isColimitOfPreserves G hK
  obtain ⟨T₁, u₀, σ₀, hσ₀⟩ :=
    IsCardinalPresentable.exists_hom_above_of_isColimit κ hG (F.map T.hom ≫ E.hom) T
  dsimp at u₀ σ₀ hσ₀
  simp only [Category.id_comp] at hσ₀
  have step (i : ι) : ∃ (T' : CostructuredArrow O₀.ι E.obj) (u : T₁ ⟶ T')
      (σ : F.obj T.left.obj ⟶ G.obj T'.left.obj),
      F.map (f i) ≫ σ = (X i).left.obj.hom ≫ G.map (f i) ≫
        G.map u₀.left.hom ≫ G.map u.left.hom ∧
      F.map T.hom ≫ E.hom = σ ≫ G.map T'.hom := by
    obtain ⟨T', u, σ, hσ, hσ'⟩ := IsCardinalPresentable.exists_of_square κ hG
      (F.map (f i)) (F.map T.hom ≫ E.hom)
      ((X i).left.obj.hom ≫ G.map (f i) ≫ G.map u₀.left.hom) (by
        dsimp
        simp only [Category.id_comp]
        rw [← F.map_comp_assoc, hf i, (X i).hom.comm]
        simp only [Category.assoc, ← G.map_comp,
          ObjectProperty.CostructuredArrow.left_hom_comp_hom u₀, hf i]
        rfl)
    dsimp at u σ hσ hσ'
    simp only [Category.id_comp] at hσ'
    exact ⟨T', u, σ, by simpa only [Category.assoc] using hσ, hσ'⟩
  choose T₁' u₁ σ₁ hσ₁ hσ₁' using step
  let J := Option ι
  have hJ : HasCardinalLT J κ := by
    simpa only [J, hasCardinalLT_option_iff _ _ (Cardinal.IsRegular.aleph0_le Fact.out)] using hι
  let T₂ : J → CostructuredArrow O₀.ι E.obj
    | none => T₁
    | some i => T₁' i
  let u₂ : ∀ j, T₁ ⟶ T₂ j
    | none => 𝟙 _
    | some i => u₁ i
  let σ₂ : ∀ j, F.obj T.left.obj ⟶ G.obj (T₂ j).left.obj
    | none => σ₀
    | some i => σ₁ i
  have hσ₂ (j : J) : F.map T.hom ≫ E.hom = σ₂ j ≫ G.map (T₂ j).hom := by
    cases j with
    | none => exact hσ₀.symm
    | some i => exact hσ₁' i
  let ν (j : J) : T ⟶ T₂ j := u₀ ≫ u₂ j
  obtain ⟨T₃, a, u₃, ha⟩ := IsCardinalFiltered.wideSpan ν hJ
  let σ₃ (j : J) := σ₂ j ≫ G.map (a j).left.hom
  have hσ₃ (j : J) : F.map T.hom ≫ E.hom = σ₃ j ≫ G.map T₃.hom := by
    simp only [σ₃, Category.assoc, ← G.map_comp,
      ObjectProperty.CostructuredArrow.left_hom_comp_hom (a j), ← hσ₂ j]
  obtain ⟨T₄, b, hb⟩ := IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT
    κ hG hJ σ₃ (fun j j' ↦ by
      dsimp
      simp only [Category.id_comp]
      rw [← hσ₃ j, ← hσ₃ j'])
  dsimp at b hb
  refine ⟨T₄, u₃ ≫ b, σ₃ none ≫ G.map b.left.hom, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, ← G.map_comp,
      ObjectProperty.CostructuredArrow.left_hom_comp_hom b]
    exact (hσ₃ none).symm
  · have hpath : u₀.left.hom ≫ (u₁ i).left.hom ≫ (a (some i)).left.hom =
        u₃.left.hom := by
      have h := congrArg (fun q : T ⟶ T₃ ↦ q.left.hom) (ha (some i))
      simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
        ν, u₂, Category.assoc] using h
    simp only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom]
    rw [← hb (some i) none]
    dsimp only [σ₃, σ₂]
    simp only [G.map_comp]
    rw [← hpath]
    simp only [← Category.assoc]
    rw [hσ₁ i]
    simp only [← Category.assoc, G.map_comp]

end CommonPentagon


section Constructions

variable (Λ : Type*) [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ]
  [WellFoundedLT Λ] [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]

private lemma exists_underlying_lift (hΛ : HasCardinalLT Λ κ) (E : Inserter F G)
    (d : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :
    ∃ (U : Δ κ E) (q : d.left.obj ⟶ U.left.obj.obj), q ≫ U.hom.hom = d.hom := by
  let O₀ := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hK := O₀.ι.denseAt E.obj
  have : PreservesColimitsOfShape (CostructuredArrow O₀.ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hG := isColimitOfPreserves G hK
  obtain ⟨T, u, σ, hσ⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ hG
    (F.map d.hom ≫ E.hom) d
  dsimp at u σ hσ
  simp only [Category.id_comp] at hσ
  obtain ⟨U, q, -, hq⟩ := exists_Δ_of_pentagon κ Λ hΛ E d.left.obj T.left.obj σ
    u.left.hom T.hom (by
      rw [hσ, ← F.map_comp_assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom u])
  exact ⟨U, u.left.hom ≫ q, by rw [Category.assoc, hq,
    ObjectProperty.CostructuredArrow.left_hom_comp_hom u]⟩

private lemma exists_family_maps {ι : Type w} (hι : HasCardinalLT ι κ)
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : ι → Δ κ E)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ∀ i, (X i).left.obj.obj ⟶ T.left.obj)
    (hf : ∀ i, f i ≫ T.hom = (X i).hom.hom) :
    ∃ (U : Δ κ E) (q : T.left.obj ⟶ U.left.obj.obj) (g : ∀ i, X i ⟶ U),
      q ≫ U.hom.hom = T.hom ∧ ∀ i, (g i).left.hom.hom = f i ≫ q := by
  obtain ⟨T', u, σ, hσ, hcomm⟩ := exists_common_pentagon κ hι E X T f hf
  obtain ⟨U, q, hq, hq'⟩ := exists_Δ_of_pentagon κ Λ hΛ E T.left.obj T'.left.obj σ
    u.left.hom T'.hom (by
      rw [hσ, ← F.map_comp_assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom u])
  let Q := u.left.hom ≫ q
  let g (i : ι) : X i ⟶ U := CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨f i ≫ Q, by
      calc
        F.map (f i ≫ Q) ≫ U.left.obj.hom =
            F.map (f i) ≫ (F.map u.left.hom ≫ F.map q ≫ U.left.obj.hom) := by
          simp only [Q, F.map_comp, Category.assoc]
        _ = F.map (f i) ≫ (σ ≫ G.map q) := by rw [hq]
        _ = (X i).left.obj.hom ≫ G.map (f i) ≫ G.map u.left.hom ≫ G.map q := by
          simp only [← Category.assoc, hcomm i]
        _ = (X i).left.obj.hom ≫ G.map (f i ≫ Q) := by
          simp only [Q, G.map_comp]⟩) (by
      apply Inserter.hom_ext
      simp only [Inserter.comp_hom, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
        Q, Category.assoc, hq', ObjectProperty.CostructuredArrow.left_hom_comp_hom u, hf i])
  refine ⟨U, Q, g, ?_, fun i ↦ rfl⟩
  simp only [Q, Category.assoc, hq', ObjectProperty.CostructuredArrow.left_hom_comp_hom u]

private lemma exists_join {ι : Type w} (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) (X : ι → Δ κ E) :
    ∃ U : Δ κ E, ∀ i, Nonempty (X i ⟶ U) := by
  let Y := fun i ↦ (presentableProjection κ E).obj (X i)
  let T := IsCardinalFiltered.max Y hι
  let f (i : ι) := (IsCardinalFiltered.toMax Y hι i).left.hom
  have hf (i : ι) : f i ≫ T.hom = (X i).hom.hom :=
    ObjectProperty.CostructuredArrow.left_hom_comp_hom (IsCardinalFiltered.toMax Y hι i)
  obtain ⟨U, -, g, -, -⟩ := exists_family_maps κ Λ hι hΛ E X T f hf
  exact ⟨U, fun i ↦ ⟨g i⟩⟩

private lemma exists_coequalize_underlying {ι : Type w} [Nonempty ι]
    (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (X : Δ κ E)
    (d : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (f : ι → (d.left.obj ⟶ X.left.obj.obj))
    (hf : ∀ i, f i ≫ X.hom.hom = d.hom) :
    ∃ (U : Δ κ E) (a : X ⟶ U), ∀ i j,
      f i ≫ a.left.hom.hom = f j ≫ a.left.hom.hom := by
  let O₀ := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hK := O₀.ι.denseAt E.obj
  obtain ⟨T, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hK X.hom.hom
  dsimp at q hq
  simp only [Category.id_comp] at hq
  obtain ⟨T', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT
    κ hK hι (fun i ↦ f i ≫ q) (fun i j ↦ by
      dsimp
      simp only [Category.id_comp, Category.assoc, hq, hf])
  dsimp at u hu
  let Y : ι → Δ κ E := fun _ ↦ X
  let q' := q ≫ u.left.hom
  have hq' : ∀ i : ι, q' ≫ T'.hom = (Y i).hom.hom := by
    intro i
    simp only [Y, q', Category.assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom u, hq]
  obtain ⟨U, q'', g, -, hg⟩ := exists_family_maps κ Λ hι hΛ E Y T' (fun _ ↦ q') hq'
  let i₀ : ι := Classical.arbitrary _
  refine ⟨U, g i₀, fun i j ↦ ?_⟩
  rw [hg i₀, ← Category.assoc, ← Category.assoc]
  rw [hu i j]
  simp only [q', Category.assoc]

/-- The canonical diagram of presentable-underlying inserters over a fixed inserter
is κ-filtered. -/
lemma isCardinalFiltered_costructuredArrow (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) :
    IsCardinalFiltered
      (CostructuredArrow
        ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ := by
  rw [isCardinalFiltered_iff']
  refine ⟨fun ι X hι ↦ exists_join κ Λ hι hΛ E X, fun ι j k f hι hι' ↦ ?_⟩
  let _ := hι'
  have hf (i : ι) : (f i).left.hom.hom ≫ k.hom.hom =
      ((presentableProjection κ E).obj j).hom := by
    have h := congrArg (fun q ↦ q.hom)
      (ObjectProperty.CostructuredArrow.left_hom_comp_hom (f i))
    exact h
  obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hι hΛ E k
    ((presentableProjection κ E).obj j) (fun i ↦ (f i).left.hom.hom) hf
  let i₀ : ι := Classical.arbitrary _
  refine ⟨U, a, f i₀ ≫ a, fun i ↦ ?_⟩
  ext
  exact ha i i₀

/-- The projection from the canonical diagram of presentable-underlying inserters over
`E` to that of κ-presentable objects over `E.obj` is final. -/
lemma final_presentableProjection (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    (presentableProjection κ E).Final := by
  let _ : IsCardinalFiltered
      (CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ :=
    isCardinalFiltered_costructuredArrow κ Λ hΛ E
  let _ : IsFiltered
      (CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :=
    isFiltered_of_isCardinalFiltered _ κ
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    obtain ⟨U, q, hq⟩ := exists_underlying_lift κ Λ hΛ E d
    exact ⟨U, ⟨CostructuredArrow.homMk (ObjectProperty.homMk q) hq⟩⟩
  · intro d X s s'
    let f : ULift.{w} Bool → (d.left.obj ⟶ X.left.obj.obj)
      | ⟨false⟩ => s.left.hom
      | ⟨true⟩ => s'.left.hom
    have hf : ∀ i, f i ≫ X.hom.hom = d.hom := by
      rintro ⟨(_ | _)⟩
      · exact ObjectProperty.CostructuredArrow.left_hom_comp_hom s
      · exact ObjectProperty.CostructuredArrow.left_hom_comp_hom s'
    have hBool : HasCardinalLT (ULift.{w} Bool) κ :=
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    obtain ⟨U, a, ha⟩ := exists_coequalize_underlying κ Λ hBool hΛ E X d f hf
    refine ⟨U, a, ?_⟩
    ext
    exact ha ⟨false⟩ ⟨true⟩

end Constructions

end CategoryTheory.Inserter.Accessible
