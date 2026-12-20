/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Accessible
public import Mathlib.CategoryTheory.Filtered.Final

import all Mathlib.CategoryTheory.Inserter.Accessible
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The canonical diagrams of inserters are filtered and final

Under the hypotheses of the inserter pentagon lemma, the presentable-underlying
inserter objects over a fixed object form a cardinal-filtered category. Its projection
to the canonical diagram of the underlying object is final. Finality is proved directly
through connectedness of structured-arrow categories, independently of the filteredness
proof.

## References

* L. Positselski, *Notes on limits of accessible categories*, Propositions 4.3 and 4.4.
-/

@[expose] public section

universe w

namespace CategoryTheory.Inserter.Accessible

open Limits

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}
  (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- The projection from presentable-underlying inserter objects over `E` to the canonical
presentable diagram of `E.obj`. -/
def canonicalProjection (E : Inserter F G) :
    CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E ⥤
      CostructuredArrow (isCardinalPresentable K κ).ι E.obj where
  obj X := CostructuredArrow.mk
    (Y := (⟨X.left.obj.obj, X.left.property⟩ :
      (isCardinalPresentable K κ).FullSubcategory)) X.hom.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.hom) (by
    exact congrArg (fun q ↦ q.hom)
      (ObjectProperty.CostructuredArrow.left_hom_comp_hom f))

@[simp]
lemma canonicalProjection_obj_hom {E : Inserter F G}
    (X : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :
    ((canonicalProjection κ E).obj X).hom = X.hom.hom := rfl

@[simp]
lemma canonicalProjection_obj_left_obj {E : Inserter F G}
    (X : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) :
    ((canonicalProjection κ E).obj X).left.obj = X.left.obj.obj := rfl

@[simp]
lemma canonicalProjection_map_left_hom {E : Inserter F G}
    {X Y : CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E} (f : X ⟶ Y) :
    ((canonicalProjection κ E).map f).left.hom = f.left.hom.hom := rfl

instance (E : Inserter F G) : (canonicalProjection κ E).Faithful where
  map_injective {X Y} f g h := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    exact congrArg (fun k ↦ k.left.hom) h

section Pentagon

variable (Λ : Type*) [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ]
  [WellFoundedLT Λ] [IsCardinalAccessibleCategory K κ]
  [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F]
  [PreservesColimitsOfShape Λ G]

section Lift

variable [F.IsCardinalAccessible κ]

/-- Every object of the canonical presentable diagram admits a morphism to the projection
of a presentable-underlying inserter object. -/
private lemma exists_map_to_canonicalProjection (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) (ξ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :
    ∃ U : Δ κ E, Nonempty (ξ ⟶ (canonicalProjection κ E).obj U) := by
  have : PreservesColimitsOfShape (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  obtain ⟨T₀, u, hu⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    ((isCardinalPresentable K κ).ι.denseAt E.obj) ξ.hom
  dsimp at u hu
  obtain ⟨T, a, σ, hσ⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj))
    (F.map ξ.hom ≫ E.hom) T₀
  dsimp at a σ hσ
  simp only [Category.id_comp] at hu hσ
  have ha : a.left.hom ≫ T.hom = T₀.hom := CostructuredArrow.w a
  obtain ⟨U, v', hp, hv⟩ := exists_Δ_of_pentagon κ Λ hΛ E ξ.left.obj T.left.obj σ
    (u ≫ a.left.hom) T.hom (by
      calc
        σ ≫ G.map T.hom = F.map ξ.hom ≫ E.hom := hσ
        _ = F.map (u ≫ T₀.hom) ≫ E.hom := by rw [hu]
        _ = F.map u ≫ F.map T₀.hom ≫ E.hom := by simp only [F.map_comp, Category.assoc]
        _ = F.map u ≫ F.map (a.left.hom ≫ T.hom) ≫ E.hom := by rw [ha]
        _ = F.map (u ≫ a.left.hom) ≫ F.map T.hom ≫ E.hom := by
          simp only [F.map_comp, Category.assoc])
  refine ⟨U, ⟨CostructuredArrow.homMk
    (ObjectProperty.homMk (u ≫ a.left.hom ≫ v')) ?_⟩⟩
  simp [canonicalProjection, Category.assoc, hv, ha, hu]

end Lift

/-- Prepare one inserter-over object for the pentagon lemma along a morphism of canonical
arrows. -/
private lemma exists_preparation (E : Inserter F G)
    {ξ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj}
    (X : Δ κ E) (q : (canonicalProjection κ E).obj X ⟶ ξ) :
    ∃ (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (a : ξ ⟶ T)
      (σ : F.obj ξ.left.obj ⟶ G.obj T.left.obj),
      σ ≫ G.map T.hom = F.map ξ.hom ≫ E.hom ∧
      F.map q.left.hom ≫ σ =
        X.left.obj.hom ≫ G.map q.left.hom ≫ G.map a.left.hom := by
  have : PreservesColimitsOfShape (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  obtain ⟨T, a, σ, h₁, h₂⟩ := IsCardinalPresentable.exists_of_square κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj))
    (F.map q.left.hom) (F.map ξ.hom ≫ E.hom)
    (X.left.obj.hom ≫ G.map q.left.hom) (by
      dsimp
      let q' : X.left.obj.obj ⟶ ξ.left.obj := q.left.hom
      have hq' : q' ≫ ξ.hom = X.hom.hom := by
        simpa only [q', canonicalProjection_obj_left_obj, canonicalProjection_obj_hom] using
          ObjectProperty.CostructuredArrow.left_hom_comp_hom q
      have hX := X.hom.comm
      simp only [Category.id_comp]
      -- Give the category solver a manifestly type-correct statement on underlying objects.
      change F.map q' ≫ F.map ξ.hom ≫ E.hom =
        (X.left.obj.hom ≫ G.map q') ≫ G.map ξ.hom
      rw [← F.map_comp_assoc, Category.assoc, ← G.map_comp, hq', hX]
      rfl)
  dsimp at h₁ h₂
  simp only [Category.id_comp] at h₁ h₂
  exact ⟨T, a, σ, h₂.symm, by rw [← Category.assoc]; exact h₁⟩

section Join

variable [F.IsCardinalAccessible κ]

/-- Common refinement of a cardinal-small family whose images have already been joined in
the canonical diagram. The returned factorizations hold in the canonical category itself. -/
private lemma exists_join_of_maps (hΛ : HasCardinalLT Λ κ) (E : Inserter F G)
    {ι : Type w} [Nonempty ι] (j : ι → Δ κ E)
    {T₀ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj}
    (q : ∀ i, (canonicalProjection κ E).obj (j i) ⟶ T₀) (hι : HasCardinalLT ι κ) :
    ∃ (T : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) (b : T₀ ⟶ T) (U : Δ κ E)
      (v : T ⟶ (canonicalProjection κ E).obj U) (f : ∀ i, j i ⟶ U),
      ∀ i, q i ≫ b ≫ v = (canonicalProjection κ E).map (f i) := by
  choose T₁ a₁ σ₁ h₁ using fun i ↦ exists_preparation κ E (j i) (q i)
  obtain ⟨T₂, b₂, b, hb⟩ := IsCardinalFiltered.wideSpan a₁ hι
  have hb' (i : ι) : (a₁ i).left.hom ≫ (b₂ i).left.hom = b.left.hom := by
    simpa using congrArg (fun m ↦ m.left.hom) (hb i)
  let τ (i : ι) := σ₁ i ≫ G.map (b₂ i).left.hom
  have hτ (i : ι) : τ i ≫ G.map T₂.hom = F.map T₀.hom ≫ E.hom := by
    dsimp [τ]
    rw [Category.assoc, ← G.map_comp,
      ObjectProperty.CostructuredArrow.left_hom_comp_hom (b₂ i), (h₁ i).1]
  have : PreservesColimitsOfShape (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  obtain ⟨T₃, c, hc⟩ := IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT κ
    (isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt E.obj)) hι τ
    (fun i k ↦ by dsimp; simp only [Category.id_comp, hτ])
  dsimp at hc
  let i₀ : ι := Classical.arbitrary _
  let σ := τ i₀ ≫ G.map c.left.hom
  have hσ : σ ≫ G.map T₃.hom = F.map T₀.hom ≫ E.hom := by
    dsimp [σ]
    rw [Category.assoc, ← G.map_comp,
      ObjectProperty.CostructuredArrow.left_hom_comp_hom c, hτ]
  have hu : F.map (b ≫ c).left.hom ≫ F.map T₃.hom ≫ E.hom = F.map T₀.hom ≫ E.hom := by
    rw [← F.map_comp_assoc, ObjectProperty.CostructuredArrow.left_hom_comp_hom (b ≫ c)]
  obtain ⟨U, v', hp, hv⟩ := exists_Δ_of_pentagon κ Λ hΛ E T₀.left.obj T₃.left.obj σ
    (b ≫ c).left.hom T₃.hom (hσ.trans hu.symm)
  let q' (i : ι) : (j i).left.obj.obj ⟶ T₀.left.obj := (q i).left.hom
  let bc : T₀.left.obj ⟶ T₃.left.obj := (b ≫ c).left.hom
  let w (i : ι) : (j i).left.obj.obj ⟶ U.left.obj.obj := q' i ≫ bc ≫ v'
  have hbc : bc ≫ T₃.hom = T₀.hom :=
    ObjectProperty.CostructuredArrow.left_hom_comp_hom (b ≫ c)
  have hpbc : σ ≫ G.map v' = F.map bc ≫ F.map v' ≫ U.left.obj.hom := by
    simpa only [bc] using hp
  have hcomm (i : ι) : F.map (w i) ≫ U.left.obj.hom =
      (j i).left.obj.hom ≫ G.map (w i) := by
    have hσi : σ = τ i ≫ G.map c.left.hom := (hc i i₀).symm
    have hpre' : F.map (q' i) ≫ σ₁ i = (j i).left.obj.hom ≫
        G.map (q' i) ≫ G.map (a₁ i).left.hom := by
      simpa only [q', canonicalProjection_obj_left_obj, Category.assoc] using (h₁ i).2
    have hab : G.map (a₁ i).left.hom ≫ G.map (b₂ i).left.hom = G.map b.left.hom := by
      rw [← G.map_comp, hb' i]
    have hbcmap : G.map b.left.hom ≫ G.map c.left.hom = G.map bc := by
      rw [← G.map_comp]
      rfl
    calc
      F.map (w i) ≫ U.left.obj.hom =
          F.map (q' i) ≫ F.map bc ≫ F.map v' ≫ U.left.obj.hom := by
        simp only [w, F.map_comp, Category.assoc]
      _ = F.map (q' i) ≫ σ ≫ G.map v' := by simp only [hpbc]
      _ = F.map (q' i) ≫ (τ i ≫ G.map c.left.hom) ≫ G.map v' := by rw [hσi]
      _ = F.map (q' i) ≫ σ₁ i ≫ G.map (b₂ i).left.hom ≫ G.map c.left.hom ≫
          G.map v' := by simp only [τ, Category.assoc]
      _ = (j i).left.obj.hom ≫ G.map (q' i) ≫ G.map (a₁ i).left.hom ≫
          G.map (b₂ i).left.hom ≫ G.map c.left.hom ≫ G.map v' := by
        rw [reassoc_of% hpre']
      _ = (j i).left.obj.hom ≫ G.map (q' i) ≫ G.map b.left.hom ≫
          G.map c.left.hom ≫ G.map v' := by
        simpa only [Category.assoc] using congrArg
          (fun t ↦ (j i).left.obj.hom ≫ G.map (q' i) ≫ t ≫
            G.map c.left.hom ≫ G.map v') hab
      _ = (j i).left.obj.hom ≫ G.map (w i) := by
        simpa only [w, G.map_comp, Category.assoc] using congrArg
          (fun t ↦ (j i).left.obj.hom ≫ G.map (q' i) ≫ t ≫ G.map v') hbcmap
  have hover (i : ι) : w i ≫ U.hom.hom = (j i).hom.hom := by
    calc
      w i ≫ U.hom.hom = q' i ≫ bc ≫ T₃.hom := by simp only [w, Category.assoc, hv]
      _ = q' i ≫ T₀.hom := by rw [hbc]
      _ = (j i).hom.hom := by
        simpa only [q', canonicalProjection_obj_left_obj, canonicalProjection_obj_hom] using
          ObjectProperty.CostructuredArrow.left_hom_comp_hom (q i)
  let f (i : ι) : j i ⟶ U := CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨w i, hcomm i⟩) (by
      apply Inserter.hom_ext
      exact hover i)
  let v : T₃ ⟶ (canonicalProjection κ E).obj U :=
    CostructuredArrow.homMk (ObjectProperty.homMk v') (by simpa [canonicalProjection] using hv)
  refine ⟨T₃, b ≫ c, U, v, f, fun i ↦ ?_⟩
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  rfl

/-- The presentable-underlying inserter-over category is `κ`-filtered. -/
lemma isCardinalFiltered_Δ (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    IsCardinalFiltered (CostructuredArrow
      ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E) κ := by
  rw [isCardinalFiltered_iff']
  constructor
  · intro ι j hι
    by_cases h : Nonempty ι
    · let _ := h
      let P := canonicalProjection κ E
      obtain ⟨T₀, ⟨q⟩⟩ := IsCardinalFiltered.exists_max (fun i ↦ P.obj (j i)) hι
      obtain ⟨_, _, U, _, f, _⟩ := exists_join_of_maps κ Λ hΛ E j q hι
      exact ⟨U, fun i ↦ ⟨f i⟩⟩
    · have : Nonempty (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :=
        IsCardinalFiltered.nonempty _ κ
      obtain ⟨U, _⟩ := exists_map_to_canonicalProjection κ Λ hΛ E (Classical.arbitrary _)
      exact ⟨U, fun i ↦ (h ⟨i⟩).elim⟩
  · intro ι X Y f hι hne
    let _ := hne
    let P := canonicalProjection κ E
    let g (i : ι) := P.map (f i)
    let T₀ := IsCardinalFiltered.coeq g hι
    let q : P.obj Y ⟶ T₀ := IsCardinalFiltered.coeqHom g hι
    let j : PUnit.{w + 1} → Δ κ E := fun _ ↦ Y
    let q' : ∀ i : PUnit.{w + 1}, P.obj (j i) ⟶ T₀ := fun _ ↦ q
    obtain ⟨_, b, U, v, a, ha⟩ := exists_join_of_maps κ Λ hΛ E j q'
      (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
    let i₀ : ι := Classical.arbitrary _
    refine ⟨U, a PUnit.unit, f i₀ ≫ a PUnit.unit, fun i ↦ ?_⟩
    apply P.map_injective
    have ha' := ha PUnit.unit
    dsimp [q', j] at ha'
    have ha'' : P.map (a PUnit.unit) = q ≫ b ≫ v := by simpa using ha'.symm
    calc
      P.map (f i) ≫ P.map (a PUnit.unit) = (g i ≫ q) ≫ b ≫ v := by
        simp [ha'', g, Category.assoc]
      _ = (g i₀ ≫ q) ≫ b ≫ v := by
        simp only [q, IsCardinalFiltered.coeq_condition]
      _ = P.map (f i₀) ≫ P.map (a PUnit.unit) := by
        simp [ha'', g, Category.assoc]

/-- Any two lifts of a canonical arrow have a cospan in the structured-arrow category. -/
private lemma exists_cospan_structuredArrow (hΛ : HasCardinalLT Λ κ)
    (E : Inserter F G) {ξ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj}
    (A B : StructuredArrow ξ (canonicalProjection κ E)) :
    ∃ (Z : StructuredArrow ξ (canonicalProjection κ E)),
      Nonempty (A ⟶ Z) ∧ Nonempty (B ⟶ Z) := by
  have : IsFiltered (CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :=
    isFiltered_of_isCardinalFiltered _ κ
  let P := canonicalProjection κ E
  let A' : Under ξ := Under.mk A.hom
  let B' : Under ξ := Under.mk B.hom
  let T₀ : Under ξ := IsFiltered.max A' B'
  let aA : A' ⟶ T₀ := IsFiltered.leftToMax A' B'
  let aB : B' ⟶ T₀ := IsFiltered.rightToMax A' B'
  let qA : P.obj A.right ⟶ T₀.right := aA.right
  let qB : P.obj B.right ⟶ T₀.right := aB.right
  let j : ULift.{w} Bool → Δ κ E := fun b ↦ cond b.down B.right A.right
  let q : ∀ b, P.obj (j b) ⟶ T₀.right := fun b ↦
    match b with
    | ULift.up false => qA
    | ULift.up true => qB
  obtain ⟨_, b, U, v, f, hf⟩ := exists_join_of_maps κ Λ hΛ E j q
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  let Z : StructuredArrow ξ P := StructuredArrow.mk (Y := U) (T₀.hom ≫ b ≫ v)
  have hA0 : A.hom ≫ qA = T₀.hom := by
    simpa [A', qA] using StructuredArrow.w aA
  have hB0 : B.hom ≫ qB = T₀.hom := by
    simpa [B', qB] using StructuredArrow.w aB
  have hA : A.hom ≫ P.map (f (ULift.up false)) = Z.hom := by
    calc
      A.hom ≫ P.map (f (ULift.up false)) = A.hom ≫ qA ≫ b ≫ v := by
        simpa [q, j, Category.assoc] using
          congrArg (fun m ↦ A.hom ≫ m) (hf (ULift.up false)).symm
      _ = (A.hom ≫ qA) ≫ b ≫ v := by simp
      _ = T₀.hom ≫ b ≫ v := by rw [hA0]
      _ = Z.hom := rfl
  have hB : B.hom ≫ P.map (f (ULift.up true)) = Z.hom := by
    calc
      B.hom ≫ P.map (f (ULift.up true)) = B.hom ≫ qB ≫ b ≫ v := by
        simpa [q, j, Category.assoc] using
          congrArg (fun m ↦ B.hom ≫ m) (hf (ULift.up true)).symm
      _ = (B.hom ≫ qB) ≫ b ≫ v := by simp
      _ = T₀.hom ≫ b ≫ v := by rw [hB0]
      _ = Z.hom := rfl
  exact ⟨Z, ⟨StructuredArrow.homMk (f (ULift.up false)) hA⟩,
    ⟨StructuredArrow.homMk (f (ULift.up true)) hB⟩⟩

/-- The projection to the canonical presentable diagram is final. -/
lemma final_canonicalProjection (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) :
    (canonicalProjection κ E).Final where
  out ξ := by
    have : Nonempty (StructuredArrow ξ (canonicalProjection κ E)) := by
      obtain ⟨U, ⟨f⟩⟩ := exists_map_to_canonicalProjection κ Λ hΛ E ξ
      exact ⟨StructuredArrow.mk f⟩
    apply zigzag_isConnected
    intro A B
    obtain ⟨Z, ⟨f⟩, ⟨g⟩⟩ := exists_cospan_structuredArrow κ Λ hΛ E A B
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (Zag.of_hom f))
      (Relation.ReflTransGen.single (Zag.of_inv g))

end Join

end Pentagon

end CategoryTheory.Inserter.Accessible
