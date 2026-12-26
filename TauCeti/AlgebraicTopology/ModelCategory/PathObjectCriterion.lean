/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.AlgebraicTopology.ModelCategory.Induced
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.CategoryTheory.EpiMono

/-!
# The cylinder and path-object criteria for acyclicity

This file proves the cylinder criterion for left-induced acyclicity and deduces the path-object
criterion for right-induced acyclicity in the opposite model categories. The replacement and its
compatibility with morphisms are not assumed to be functorial. No accessibility or presentability
hypothesis is used.

## Main results

* `HomotopicalAlgebra.cylinder_acyclicity`: the cylinder criterion.
* `HomotopicalAlgebra.pathObject_acyclicity`: the path-object criterion.

## References

* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, A necessary and sufficient condition for
  induced model structures, Theorem 2.2.1.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty Opposite

universe vM vK vC uM uK uC

variable {M : Type uM} [Category.{vM} M] [ModelCategory M]
  {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C]

/-- Two-out-of-six for the middle map, via the canonical localization of a model category. -/
private lemma weakEquivalence_middle {A B C D : M} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    [WeakEquivalence (f ≫ g)] [WeakEquivalence (g ≫ h)] : WeakEquivalence g := by
  let L := (weakEquivalences M).Q
  apply (weakEquivalence_iff_isIso_map L g).2
  apply IsIso.of_isIso_comp_of_isIso_comp (f := L.map f) (h := L.map h)
  · rw [← L.map_comp]
    exact (weakEquivalence_iff_isIso_map L _).1 inferInstance
  · rw [← L.map_comp]
    exact (weakEquivalence_iff_isIso_map L _).1 inferInstance

/-- Two-out-of-six followed by two-out-of-three, in the image of a functor. -/
private lemma weakEquivalence_of_two_composites (V : K ⥤ M)
    {A B X Y : K} (a : A ⟶ B) (s : B ⟶ X) (f : X ⟶ Y)
    (ha : WeakEquivalence (V.map (a ≫ s))) (hs : WeakEquivalence (V.map (s ≫ f))) :
    WeakEquivalence (V.map f) := by
  let _ : WeakEquivalence (V.map a ≫ V.map s) := by
    rw [← V.map_comp]
    exact ha
  let _ : WeakEquivalence (V.map s ≫ V.map f) := by
    rw [← V.map_comp]
    exact hs
  let _ : WeakEquivalence (V.map s) := weakEquivalence_middle (V.map a) (V.map s) (V.map f)
  exact weakEquivalence_of_precomp (V.map s) (V.map f)

/-- The cylinder criterion for left-induced acyclicity. Compatibility is required only for the
chosen replacement on each individual morphism, not for a functor `Q`. -/
theorem cylinder_acyclicity [HasInitial K] [HasBinaryCoproducts K]
    (V : K ⥤ M) [V.IsLeftAdjoint] (Q : K → K) (ε : ∀ X, Q X ⟶ X)
    (Cyl : K → K) (j : ∀ X, Q X ⨿ Q X ⟶ Cyl X) (π : ∀ X, Cyl X ⟶ Q X)
    (hε : ∀ X, (weakEquivalences M).inverseImage V (ε X))
    (hcof : ∀ X, IsCofibrant (V.obj (Q X)))
    (hQ : ∀ {X Y : K} (f : X ⟶ Y), ∃ Qf : Q X ⟶ Q Y, Qf ≫ ε Y = ε X ≫ f)
    (hfac : ∀ X, j X ≫ π X = codiag (Q X))
    (hj : ∀ X, (cofibrations M).inverseImage V (j X))
    (hπ : ∀ X, (weakEquivalences M).inverseImage V (π X)) :
    ((cofibrations M).inverseImage V).rlp ≤ (weakEquivalences M).inverseImage V := by
  intro X Y f hf
  obtain ⟨Qf, hQf⟩ := hQ f
  have hi : (cofibrations M).inverseImage V (initial.to (Q Y)) :=
    (cofibration_iff _).1 <|
      (isCofibrant_iff_of_isInitial (V.map (initial.to (Q Y)))
        (isColimitOfHasInitialOfPreservesColimit V)).1 (hcof Y)
  let _ : HasLiftingProperty (initial.to (Q Y)) f := hf _ hi
  let sq₁ : CommSq (initial.to X) (initial.to (Q Y)) f (ε Y) := ⟨by simp⟩
  let s : Q Y ⟶ X := sq₁.lift
  have hsf : s ≫ f = ε Y := sq₁.fac_right
  have hinl : coprod.inl ≫ j X ≫ π X = 𝟙 _ := by simp [hfac]
  have hinr : coprod.inr ≫ j X ≫ π X = 𝟙 _ := by simp [hfac]
  let sq₂ : CommSq (coprod.desc (ε X) (Qf ≫ s)) (j X) f (π X ≫ ε X ≫ f) :=
    ⟨by apply coprod.hom_ext <;> simp [reassoc_of% hinl, reassoc_of% hinr, hsf, hQf]⟩
  let _ : HasLiftingProperty (j X) f := hf _ (hj X)
  let h : Cyl X ⟶ X := sq₂.lift
  let k : Q X ⟶ Cyl X := coprod.inl ≫ j X
  let k' : Q X ⟶ Cyl X := coprod.inr ≫ j X
  have hkπ : k ≫ π X = 𝟙 _ := by simpa only [k, Category.assoc] using hinl
  have hk'π : k' ≫ π X = 𝟙 _ := by simpa only [k', Category.assoc] using hinr
  let _ : WeakEquivalence (V.map (π X)) := (weakEquivalence_iff _).2 (hπ X)
  let _ : WeakEquivalence (V.map k) := weakEquivalence_of_postcomp_of_fac (by
    rw [← V.map_comp, hkπ, V.map_id])
  let _ : WeakEquivalence (V.map k') := weakEquivalence_of_postcomp_of_fac (by
    rw [← V.map_comp, hk'π, V.map_id])
  have hkh : k ≫ h = ε X := by
    have := coprod.inl ≫= sq₂.fac_left
    simpa only [k, Category.assoc, coprod.inl_desc] using this
  have hk'h : k' ≫ h = Qf ≫ s := by
    have := coprod.inr ≫= sq₂.fac_left
    simpa only [k', Category.assoc, coprod.inr_desc] using this
  let _ : WeakEquivalence (V.map (ε X)) := (weakEquivalence_iff _).2 (hε X)
  let _ : WeakEquivalence (V.map h) := weakEquivalence_of_precomp_of_fac (by
    rw [← V.map_comp, hkh])
  have hQfs : WeakEquivalence (V.map (Qf ≫ s)) := by
    rw [← hk'h, V.map_comp]; infer_instance
  exact (weakEquivalence_iff _).1 <| weakEquivalence_of_two_composites V Qf s f hQfs (by
    rw [hsf]; exact (weakEquivalence_iff _).2 (hε Y))

/-- Fibrant objects become cofibrant in the opposite model category. -/
private lemma isCofibrant_op_of_isFibrant {X : M} (hX : IsFibrant X) :
    IsCofibrant (op X) :=
  (isCofibrant_iff_of_isInitial (terminal.from X).op terminalIsTerminal.op).2
    ((cofibration_op_iff _).2 hX)

/-- The path-object criterion for right-induced acyclicity, deduced from the cylinder criterion
in the opposite model categories. -/
private lemma pathObject_acyclicity_aux (U : C ⥤ M) [U.IsRightAdjoint]
    [HasFiniteLimits C]
    (R : C → C) (ψ : ∀ X, X ⟶ R X)
    (hψ : ∀ X, (weakEquivalences M).inverseImage U (ψ X))
    (hfib : ∀ X, IsFibrant (U.obj (R X)))
    (Rα : ∀ {X Y : C} (_α : X ⟶ Y), R X ⟶ R Y)
    (hRα : ∀ {X Y : C} (α : X ⟶ Y), ψ X ≫ Rα α = α ≫ ψ Y)
    (Path : C → C) (w : ∀ X, R X ⟶ Path X) (p : ∀ X, Path X ⟶ R X ⨯ R X)
    (hfac : ∀ X, w X ≫ p X = diag (R X))
    (hw : ∀ X, (weakEquivalences M).inverseImage U (w X))
    (hp : ∀ X, (fibrations M).inverseImage U (p X)) :
    ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U := by
  let j : ∀ X : Cᵒᵖ, op (R X.unop) ⨿ op (R X.unop) ⟶ op (Path X.unop) :=
    fun X ↦ (opProdIsoCoprod (R X.unop) (R X.unop)).inv ≫ (p X.unop).op
  have h := cylinder_acyclicity (M := Mᵒᵖ) (K := Cᵒᵖ)
    (V := U.op) (Q := fun X ↦ op (R X.unop)) (ε := fun X ↦ (ψ X.unop).op)
    (Cyl := fun X ↦ op (Path X.unop)) (j := j) (π := fun X ↦ (w X.unop).op)
    (hε := fun X ↦ hψ X.unop)
    (hcof := fun X ↦ isCofibrant_op_of_isFibrant (hfib X.unop))
    (hQ := by
      intro X Y α
      refine ⟨(Rα α.unop).op, Quiver.Hom.unop_inj ?_⟩
      simpa only [unop_comp, Quiver.Hom.unop_op] using hRα α.unop)
    (hfac := by
      intro X
      dsimp [j]
      apply coprod.hom_ext <;> simp [← op_comp, hfac])
    (hj := by
      intro X
      change cofibrations Mᵒᵖ (U.op.map (j X))
      rw [U.op.map_comp, (cofibrations Mᵒᵖ).cancel_left_of_respectsIso]
      exact hp X.unop)
    (hπ := fun X ↦ hw X.unop)
  intro X Y f hf
  exact h f.op (by
    intro A B i hi
    exact (HasLiftingProperty.iff_unop i f.op).2 (hf i.unop hi))

/-- The five-class right-induced model structure obtained from the path-object criterion. -/
theorem exists_rightInduced_of_pathObject (U : C ⥤ M) [U.IsRightAdjoint]
    [HasFiniteLimits C] [HasFiniteColimits C]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U)]
    (R : C → C) (ψ : ∀ X, X ⟶ R X)
    (hψ : ∀ X, (weakEquivalences M).inverseImage U (ψ X))
    (hfib : ∀ X, IsFibrant (U.obj (R X)))
    (Rα : ∀ {X Y : C} (_α : X ⟶ Y), R X ⟶ R Y)
    (hRα : ∀ {X Y : C} (α : X ⟶ Y), ψ X ≫ Rα α = α ≫ ψ Y)
    (Path : C → C) (w : ∀ X, R X ⟶ Path X) (p : ∀ X, Path X ⟶ R X ⨯ R X)
    (hfac : ∀ X, w X ≫ p X = diag (R X))
    (hw : ∀ X, (weakEquivalences M).inverseImage U (w X))
    (hp : ∀ X, (fibrations M).inverseImage U (p X)) :
    (∃ MC : ModelCategory C,
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (weakEquivalences M).inverseImage U ∧
        @fibrations _ _ MC.categoryWithFibrations = (fibrations M).inverseImage U ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((trivialFibrations M).inverseImage U).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((fibrations M).inverseImage U).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (trivialFibrations M).inverseImage U) :=
  (exists_rightInduced_iff U).2
    (pathObject_acyclicity_aux U R ψ hψ hfib Rα hRα Path w p hfac hw hp)

/-- The path-object acyclicity criterion, with the factorization hypotheses used by
`exists_rightInduced_iff` retained explicitly. -/
theorem pathObject_acyclicity (U : C ⥤ M) [U.IsRightAdjoint]
    [HasFiniteLimits C] [HasFiniteColimits C]
    [HasFactorization ((trivialFibrations M).inverseImage U).llp
      ((trivialFibrations M).inverseImage U)]
    [HasFactorization ((fibrations M).inverseImage U).llp
      ((fibrations M).inverseImage U)]
    (R : C → C) (ψ : ∀ X, X ⟶ R X)
    (hψ : ∀ X, (weakEquivalences M).inverseImage U (ψ X))
    (hfib : ∀ X, IsFibrant (U.obj (R X)))
    (Rα : ∀ {X Y : C} (_α : X ⟶ Y), R X ⟶ R Y)
    (hRα : ∀ {X Y : C} (α : X ⟶ Y), ψ X ≫ Rα α = α ≫ ψ Y)
    (Path : C → C) (w : ∀ X, R X ⟶ Path X) (p : ∀ X, Path X ⟶ R X ⨯ R X)
    (hfac : ∀ X, w X ≫ p X = diag (R X))
    (hw : ∀ X, (weakEquivalences M).inverseImage U (w X))
    (hp : ∀ X, (fibrations M).inverseImage U (p X)) :
    ((fibrations M).inverseImage U).llp ≤ (weakEquivalences M).inverseImage U :=
  (exists_rightInduced_iff U).1
    (exists_rightInduced_of_pathObject U R ψ hψ hfib Rα hRα Path w p hfac hw hp)

end HomotopicalAlgebra
