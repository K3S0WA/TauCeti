/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Induced
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The path-object acyclicity criterion

This file proves the path-object criterion for acyclicity of a right-induced model structure.
The argument uses only lifting, factorization, pushouts, retracts, and two-out-of-three.
In particular, the two-out-of-six cancellation is proved directly by cofibrant replacement
and a pushout-retract argument, rather than by localization.

## Main results

* `HomotopicalAlgebra.weakEquivalence_of_comp_left_right`: elementary two-out-of-six.
* `HomotopicalAlgebra.rightInduced_acyclicity_of_pathObject`: the acyclicity criterion.
* `HomotopicalAlgebra.exists_rightInduced_of_pathObject`: the five-class packaging.

## References

* Hess, Kędziorek, Riehl, and Shipley, Theorem 2.2.1 (dualized).
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Every object has a cofibrant replacement by a trivial fibration. -/
lemma exists_cofibrant_replacement (X : C) :
    ∃ (Q : C) (p : Q ⟶ X), IsCofibrant Q ∧ Fibration p ∧ WeakEquivalence p := by
  let d := factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  have hQ : IsCofibrant d.Z := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to d.Z) d.i]
    exact ⟨d.hi⟩
  exact ⟨d.Z, d.p, hQ, ⟨d.hp.1⟩, ⟨d.hp.2⟩⟩

/-- Lift a map between cofibrant replacements of its source and target. -/
lemma exists_cofibrant_replacement_map {A B QA QB : C} (qA : QA ⟶ A) (qB : QB ⟶ B)
    [IsCofibrant QA] [Fibration qB] [WeakEquivalence qB] (f : A ⟶ B) :
    ∃ f' : QA ⟶ QB, f' ≫ qB = qA ≫ f := by
  let sq : CommSq (initial.to QB) (initial.to QA) qB (qA ≫ f) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- Middle-map cancellation between cofibrant objects, in the form giving the last map. -/
lemma weakEquivalence_last_of_cofibrant {A B E D : C} (u : A ⟶ B) (v : B ⟶ E)
    (w : E ⟶ D) [IsCofibrant A] [IsCofibrant E]
    [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] : WeakEquivalence w := by
  let h : CofibrantBrownFactorization (u ≫ v) := Classical.arbitrary _
  let g : pushout u h.i ⟶ E := pushout.desc v h.p (by rw [h.fac])
  let s : E ⟶ pushout u h.i := h.s ≫ pushout.inr u h.i
  have hsg : s ≫ g = 𝟙 E := by simp [s, g]
  have hkW : WeakEquivalence (pushout.inl u h.i) := by
    have hi : trivialCofibrations C h.i := ⟨mem_cofibrations h.i, mem_weakEquivalences h.i⟩
    have hk := (trivialCofibrations C).of_isPushout (IsPushout.of_hasPushout u h.i) hi
    exact ⟨hk.2⟩
  let _ := hkW
  have hkgw : WeakEquivalence (pushout.inl u h.i ≫ (g ≫ w)) := by
    rw [← Category.assoc, show pushout.inl u h.i ≫ g = v by simp [g]]
    infer_instance
  have hgw : WeakEquivalence (g ≫ w) :=
    weakEquivalence_of_precomp (pushout.inl u h.i) (g ≫ w)
  let r : RetractArrow w (g ≫ w) :=
    { i := Arrow.homMk s (𝟙 D) (by
        dsimp
        rw [← Category.assoc, hsg, Category.id_comp, Category.comp_id])
      r := Arrow.homMk g (𝟙 D) (by simp) }
  rw [weakEquivalence_iff]
  exact of_retract r (mem_weakEquivalences (g ≫ w))

/-- Two-out-of-six between cofibrant objects. -/
lemma weakEquivalence_of_comp_left_right_of_cofibrant {A B E D : C}
    (u : A ⟶ B) (v : B ⟶ E) (w : E ⟶ D)
    [IsCofibrant A] [IsCofibrant E]
    [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence u ∧ WeakEquivalence v ∧ WeakEquivalence w ∧
      WeakEquivalence (u ≫ v ≫ w) := by
  have hw := weakEquivalence_last_of_cofibrant u v w
  let _ := hw
  have hv : WeakEquivalence v := weakEquivalence_of_postcomp v w
  let _ := hv
  have hu : WeakEquivalence u := weakEquivalence_of_postcomp u v
  let _ := hu
  exact ⟨hu, hv, hw, inferInstance⟩

/-- Transfer a weak equivalence through a square between cofibrant replacements. -/
lemma weakEquivalence_of_replacement_map {A B QA QB : C} {qA : QA ⟶ A} {qB : QB ⟶ B}
    {f : A ⟶ B} {f' : QA ⟶ QB} [WeakEquivalence qA] [WeakEquivalence qB]
    [WeakEquivalence f'] (fac : f' ≫ qB = qA ≫ f) : WeakEquivalence f := by
  have h : WeakEquivalence (qA ≫ f) := by
    rw [← fac]
    infer_instance
  exact weakEquivalence_of_precomp qA f

/-- Composite of two maps lifted to cofibrant replacements is a weak equivalence if the
composite downstairs is one. -/
lemma weakEquivalence_comp_of_replacement_maps {A B E QA QB QE : C}
    {qA : QA ⟶ A} {qB : QB ⟶ B} {qE : QE ⟶ E}
    {u : A ⟶ B} {v : B ⟶ E} {u' : QA ⟶ QB} {v' : QB ⟶ QE}
    [WeakEquivalence qA] [WeakEquivalence qE] [WeakEquivalence (u ≫ v)]
    (hu : u' ≫ qB = qA ≫ u) (hv : v' ≫ qE = qB ≫ v) :
    WeakEquivalence (u' ≫ v') := by
  have h : WeakEquivalence ((u' ≫ v') ≫ qE) := by
    rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc]
    infer_instance
  exact weakEquivalence_of_postcomp (u' ≫ v') qE

/-- Weak equivalences in a model category satisfy two-out-of-six. -/
theorem weakEquivalence_of_comp_left_right {A B E D : C}
    (u : A ⟶ B) (v : B ⟶ E) (w : E ⟶ D)
    [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence u ∧ WeakEquivalence v ∧ WeakEquivalence w ∧
      WeakEquivalence (u ≫ v ≫ w) := by
  obtain ⟨QA, qA, hQA, _, hwA⟩ := exists_cofibrant_replacement A
  obtain ⟨QB, qB, hQB, hfB, hwB⟩ := exists_cofibrant_replacement B
  obtain ⟨QE, qE, hQE, hfE, hwE⟩ := exists_cofibrant_replacement E
  obtain ⟨QD, qD, hQD, hfD, hwD⟩ := exists_cofibrant_replacement D
  let _ := hQA; let _ := hQB; let _ := hQE; let _ := hQD
  let _ := hfB; let _ := hfE; let _ := hfD
  let _ := hwA; let _ := hwB; let _ := hwE; let _ := hwD
  obtain ⟨u', hu⟩ := exists_cofibrant_replacement_map qA qB u
  obtain ⟨v', hv⟩ := exists_cofibrant_replacement_map qB qE v
  obtain ⟨w', hw⟩ := exists_cofibrant_replacement_map qE qD w
  let _ : WeakEquivalence (u' ≫ v') := weakEquivalence_comp_of_replacement_maps hu hv
  let _ : WeakEquivalence (v' ≫ w') := weakEquivalence_comp_of_replacement_maps hv hw
  obtain ⟨hu', hv', hw', -⟩ := weakEquivalence_of_comp_left_right_of_cofibrant u' v' w'
  let _ := hu'
  let _ := hv'
  let _ := hw'
  have hu0 := weakEquivalence_of_replacement_map hu
  have hv0 := weakEquivalence_of_replacement_map hv
  have hw0 := weakEquivalence_of_replacement_map hw
  let _ := hu0
  let _ := hv0
  let _ := hw0
  exact ⟨hu0, hv0, hw0, inferInstance⟩


universe v' u'

variable {M : Type u} [Category.{v} M] [ModelCategory M]
variable {N : Type u'} [Category.{v'} N] [HasFiniteLimits N]

/-- Two maps with a common path are weak equivalences simultaneously. This elementary form
avoids transporting products through the functor. -/
lemma weakEquivalence_of_path_homotopy (U : N ⥤ M) {Y B P : N} (H : Y ⟶ P)
    (p : P ⟶ B ⨯ B) (k l : Y ⟶ B)
    [WeakEquivalence (U.map (p ≫ prod.fst))] [WeakEquivalence (U.map (p ≫ prod.snd))]
    [WeakEquivalence (U.map l)] (h₀ : H ≫ p ≫ prod.fst = k)
    (h₁ : H ≫ p ≫ prod.snd = l) : WeakEquivalence (U.map k) := by
  have hHl : WeakEquivalence (U.map H ≫ U.map (p ≫ prod.snd)) := by
    rw [← U.map_comp, h₁]
    infer_instance
  have hH : WeakEquivalence (U.map H) :=
    weakEquivalence_of_postcomp (U.map H) (U.map (p ≫ prod.snd))
  let _ := hH
  have h : WeakEquivalence (U.map H ≫ U.map (p ≫ prod.fst)) := inferInstance
  rw [← U.map_comp, h₀] at h
  exact h

/-- The two projections of a path-object factorization are weak equivalences after applying
any functor that preserves the weak equivalence in the first factor. -/
lemma weakEquivalence_path_projections (U : N ⥤ M) {B P : N} (w : B ⟶ P)
    (p : P ⟶ B ⨯ B) (h : w ≫ p = diag B) [WeakEquivalence (U.map w)] :
    WeakEquivalence (U.map (p ≫ prod.fst)) ∧ WeakEquivalence (U.map (p ≫ prod.snd)) := by
  have hfac₀ : w ≫ (p ≫ prod.fst) = 𝟙 B := by
    rw [← Category.assoc, h]
    simp
  have hfac₁ : w ≫ (p ≫ prod.snd) = 𝟙 B := by
    rw [← Category.assoc, h]
    simp
  have h₀ : WeakEquivalence (U.map w ≫ U.map (p ≫ prod.fst)) := by
    rw [← U.map_comp, hfac₀, U.map_id]
    infer_instance
  have h₁ : WeakEquivalence (U.map w ≫ U.map (p ≫ prod.snd)) := by
    rw [← U.map_comp, hfac₁, U.map_id]
    infer_instance
  exact ⟨weakEquivalence_of_precomp (U.map w) (U.map (p ≫ prod.fst)),
    weakEquivalence_of_precomp (U.map w) (U.map (p ≫ prod.snd))⟩

/-- The path-object lift shows that `g ≫ r` is a weak equivalence after applying `U`. -/
lemma weakEquivalence_comp_of_path_lift (U : N ⥤ M) {X Y A B P : N}
    (f : X ⟶ Y) (g : Y ⟶ A) (r : A ⟶ B) (ψX : X ⟶ A) (ψY : Y ⟶ B)
    (w : B ⟶ P) (p : P ⟶ B ⨯ B)
    (hf : ((fibrations M).inverseImage U).llp f)
    (hfg : f ≫ g = ψX) (hr : ψX ≫ r = f ≫ ψY) (hwp : w ≫ p = diag B)
    [WeakEquivalence (U.map w)] [WeakEquivalence (U.map ψY)]
    [Fibration (U.map p)] : WeakEquivalence (U.map g ≫ U.map r) := by
  obtain ⟨hp₀, hp₁⟩ := weakEquivalence_path_projections U w p hwp
  let _ := hp₀; let _ := hp₁
  let sq : CommSq ((f ≫ ψY) ≫ w) f p (prod.lift (g ≫ r) ψY) := ⟨by
    rw [Category.assoc, hwp]
    apply prod.hom_ext
    · simp only [diag, prod.lift_fst, prod.comp_lift, Category.comp_id]
      rw [← hr, ← hfg, Category.assoc]
    · simp [diag]⟩
  let _ : HasLiftingProperty f p := hf p (mem_fibrations (U.map p))
  simpa only [U.map_comp] using weakEquivalence_of_path_homotopy U sq.lift p (g ≫ r) ψY
    (by rw [← Category.assoc, sq.fac_right, prod.lift_fst])
    (by rw [← Category.assoc, sq.fac_right, prod.lift_snd])

/-- **Path-object acyclicity criterion.** The replacement on morphisms is only required to
exist separately for each map; no functoriality is assumed. -/
theorem rightInduced_acyclicity_of_pathObject (U : N ⥤ M) [U.IsRightAdjoint]
    [HasFiniteColimits N]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U)]
    (R : N → N) (ψ : ∀ X, X ⟶ R X)
    (hψ : ∀ X, WeakEquivalence (U.map (ψ X)))
    (hR : ∀ X, IsFibrant (U.obj (R X)))
    (hRmap : ∀ {X Y} (α : X ⟶ Y), ∃ Rα : R X ⟶ R Y, ψ X ≫ Rα = α ≫ ψ Y)
    (hpath : ∀ X, ∃ (P : N) (w : R X ⟶ P) (p : P ⟶ R X ⨯ R X),
      w ≫ p = diag (R X) ∧ WeakEquivalence (U.map w) ∧ Fibration (U.map p)) :
    ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U := by
  apply (exists_rightInduced_iff U).1
  apply (exists_rightInduced_iff U).2
  intro X Y f hf
  obtain ⟨Rf, hRf⟩ := hRmap f
  let _ := hψ X; let _ := hψ Y
  have ht : Fibration (U.map (terminal.from (R X))) :=
    (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj U (⊤_ N))).1 (hR X)
  let _ := ht
  let sq : CommSq (ψ X) f (terminal.from (R X)) (terminal.from Y) := ⟨by simp⟩
  let _ : HasLiftingProperty f (terminal.from (R X)) := hf _ (mem_fibrations _)
  let g : Y ⟶ R X := sq.lift
  have hfg : f ≫ g = ψ X := sq.fac_left
  obtain ⟨P, w, p, hwp, hw, hp⟩ := hpath Y
  let _ := hw; let _ := hp
  have hbr : WeakEquivalence (U.map g ≫ U.map Rf) :=
    weakEquivalence_comp_of_path_lift U f g Rf (ψ X) (ψ Y) w p hf hfg hRf hwp
  have hab : WeakEquivalence (U.map f ≫ U.map g) := by
    rw [← U.map_comp, hfg]
    infer_instance
  let _ := hab; let _ := hbr
  exact (weakEquivalence_of_comp_left_right (U.map f) (U.map g) (U.map Rf)).1.mem

/-- The five-class right-induced model structure obtained from the path-object criterion. -/
theorem exists_rightInduced_of_pathObject (U : N ⥤ M) [U.IsRightAdjoint]
    [HasFiniteColimits N]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U)]
    (R : N → N) (ψ : ∀ X, X ⟶ R X)
    (hψ : ∀ X, WeakEquivalence (U.map (ψ X)))
    (hR : ∀ X, IsFibrant (U.obj (R X)))
    (hRmap : ∀ {X Y} (α : X ⟶ Y), ∃ Rα : R X ⟶ R Y, ψ X ≫ Rα = α ≫ ψ Y)
    (hpath : ∀ X, ∃ (P : N) (w : R X ⟶ P) (p : P ⟶ R X ⨯ R X),
      w ≫ p = diag (R X) ∧ WeakEquivalence (U.map w) ∧ Fibration (U.map p)) :
    ∃ MC : ModelCategory N,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U :=
  (exists_rightInduced_iff U).2
    (rightInduced_acyclicity_of_pathObject U R ψ hψ hR hRmap hpath)

end HomotopicalAlgebra
