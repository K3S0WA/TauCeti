/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Localization

/-!
# Uniqueness of a model structure

Two model structures on a category with the same cofibrations and the same fibrant objects have
the same weak equivalences and coincide. The proof identifies trivial fibrations by lifting,
reuses very good cylinders on a common precylinder, detects weak equivalences between cofibrant
objects by left homotopy into fibrant objects, and reduces arbitrary maps by cofibrant resolution.
The reverse direction of the detection criterion uses localization and the coyoneda inversion
test together with `weakEquivalence_iff_isIso_map`.

## References

* A. Joyal, *The theory of quasi-categories and its applications*, Proposition E.1.10.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C]

private lemma rightHomotopyClass_precomp_bijective_iff
    (M : ModelCategory C) {X Y Z : C} (f : X ⟶ Y)
    (hX : letI := M; IsCofibrant X) (hY : letI := M; IsCofibrant Y)
    (hZ : letI := M; IsFibrant Z) :
    let _ := M
    Function.Bijective (fun (g : RightHomotopyClass Y Z) ↦ g.precomp f) ↔
      ((∀ (g₁ g₂ : Y ⟶ Z), LeftHomotopyRel (f ≫ g₁) (f ≫ g₂) →
          LeftHomotopyRel g₁ g₂) ∧
        (∀ g : X ⟶ Z, ∃ g' : Y ⟶ Z, LeftHomotopyRel (f ≫ g') g)) := by
  let _ := M
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : IsFibrant Z := hZ
  constructor
  · intro h
    constructor
    · intro g₁ g₂ hg
      rw [leftHomotopyRel_iff_rightHomotopyRel,
        ← RightHomotopyClass.mk_eq_mk_iff]
      apply h.1
      simp only [RightHomotopyClass.precomp_mk, RightHomotopyClass.mk_eq_mk_iff]
      rwa [← leftHomotopyRel_iff_rightHomotopyRel]
    · intro g
      obtain ⟨q, hq⟩ := h.2 (.mk g)
      obtain ⟨q, rfl⟩ := q.mk_surjective
      refine ⟨q, ?_⟩
      rw [leftHomotopyRel_iff_rightHomotopyRel,
        ← RightHomotopyClass.mk_eq_mk_iff]
      simpa using hq
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := q₁.mk_surjective
      obtain ⟨g₂, rfl⟩ := q₂.mk_surjective
      simp only [RightHomotopyClass.precomp_mk,
        RightHomotopyClass.mk_eq_mk_iff] at hq ⊢
      rw [← leftHomotopyRel_iff_rightHomotopyRel] at hq ⊢
      exact hinj _ _ hq
    · intro q
      obtain ⟨g, rfl⟩ := q.mk_surjective
      obtain ⟨g', hg⟩ := hsurj g
      refine ⟨.mk g', ?_⟩
      simp only [RightHomotopyClass.precomp_mk, RightHomotopyClass.mk_eq_mk_iff]
      rwa [← leftHomotopyRel_iff_rightHomotopyRel]

private lemma bijective_map_precomp_to_fibrant
    (M : ModelCategory C) {X Y Z : C} (f : X ⟶ Y)
    (hX : letI := M; IsCofibrant X) (hY : letI := M; IsCofibrant Y)
    (hZ : letI := M; IsFibrant Z)
    (h : letI := M;
      ((∀ (g₁ g₂ : Y ⟶ Z), LeftHomotopyRel (f ≫ g₁) (f ≫ g₂) →
          LeftHomotopyRel g₁ g₂) ∧
        (∀ g : X ⟶ Z, ∃ g' : Y ⟶ Z, LeftHomotopyRel (f ≫ g') g))) :
    let _ := M
    Function.Bijective (fun (x : (weakEquivalences C).Q.obj Y ⟶
      (weakEquivalences C).Q.obj Z) ↦ (weakEquivalences C).Q.map f ≫ x) := by
  let _ := M
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : IsFibrant Z := hZ
  have hQY := bijective_rightHomotopyClassToHom (weakEquivalences C).Q Y Z
  have hQX := bijective_rightHomotopyClassToHom (weakEquivalences C).Q X Z
  have hpre := (rightHomotopyClass_precomp_bijective_iff M f hX hY inferInstance).2
    h
  have hZ : Function.Bijective
      (fun (x : (weakEquivalences C).Q.obj Y ⟶ (weakEquivalences C).Q.obj Z) ↦
        (weakEquivalences C).Q.map f ≫ x) := by
    constructor
    · intro x y hxy
      obtain ⟨q₁, rfl⟩ := hQY.2 x
      obtain ⟨q₂, rfl⟩ := hQY.2 y
      obtain ⟨g₁, rfl⟩ := q₁.mk_surjective
      obtain ⟨g₂, rfl⟩ := q₂.mk_surjective
      apply congrArg (rightHomotopyClassToHom (weakEquivalences C).Q)
      apply hpre.1
      apply hQX.1
      simpa using hxy
    · intro y
      obtain ⟨q, rfl⟩ := hQX.2 y
      obtain ⟨g, rfl⟩ := q.mk_surjective
      obtain ⟨q', hq'⟩ := hpre.2 (.mk g)
      obtain ⟨g', rfl⟩ := q'.mk_surjective
      refine ⟨rightHomotopyClassToHom (weakEquivalences C).Q (.mk g'), ?_⟩
      have hq := congrArg (rightHomotopyClassToHom (weakEquivalences C).Q) hq'
      simpa using hq
  exact hZ

private lemma isIso_map_of_leftHomotopyRel_precomp
    (M : ModelCategory C) {X Y : C} (f : X ⟶ Y)
    (hX : letI := M; IsCofibrant X) (hY : letI := M; IsCofibrant Y)
    (h : letI := M; ∀ (Z : C), IsFibrant Z →
      ((∀ (g₁ g₂ : Y ⟶ Z), LeftHomotopyRel (f ≫ g₁) (f ≫ g₂) →
          LeftHomotopyRel g₁ g₂) ∧
        (∀ g : X ⟶ Z, ∃ g' : Y ⟶ Z, LeftHomotopyRel (f ≫ g') g))) :
    let _ := M
    IsIso ((weakEquivalences C).Q.map f) := by
  let _ := M
  apply isIso_of_coyoneda_map_bijective
  intro T
  let T₀ := (weakEquivalences C).Q.objPreimage T
  let Z := FibrantObject.HoCat.resolutionObj T₀
  let j := FibrantObject.HoCat.iResolutionObj T₀
  have hj : IsIso ((weakEquivalences C).Q.map j) :=
    Localization.inverts (weakEquivalences C).Q (weakEquivalences C) j
      ((weakEquivalence_iff j).1 inferInstance)
  let _ := hj
  let e : T ≅ (weakEquivalences C).Q.obj Z :=
    ((weakEquivalences C).Q.objObjPreimageIso T).symm ≪≫
      asIso ((weakEquivalences C).Q.map j)
  have hpostY : Function.Bijective (fun (x : (weakEquivalences C).Q.obj Y ⟶ T) ↦
      x ≫ e.hom) := e.homToEquiv.bijective
  have hpostX : Function.Bijective (fun (x : (weakEquivalences C).Q.obj X ⟶ T) ↦
      x ≫ e.hom) := e.homToEquiv.bijective
  have hZ := bijective_map_precomp_to_fibrant M f hX hY inferInstance (h Z inferInstance)
  constructor
  · intro x y hxy
    dsimp only at hxy
    apply hpostY.1
    apply hZ.1
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ e.hom) hxy).trans
        (Category.assoc _ _ _))
  · intro y
    obtain ⟨x, hx⟩ := hZ.2 (y ≫ e.hom)
    obtain ⟨x', hx'⟩ := hpostY.2 x
    dsimp only at hx hx'
    refine ⟨x', hpostX.1 ?_⟩
    calc
      ((weakEquivalences C).Q.map f ≫ x') ≫ e.hom =
          (weakEquivalences C).Q.map f ≫ (x' ≫ e.hom) :=
        Category.assoc _ _ _
      _ = (weakEquivalences C).Q.map f ≫ x := by rw [hx']
      _ = y ≫ e.hom := hx

/-- A map between cofibrant objects is a weak equivalence exactly when precomposition
reflects and lifts left-homotopy classes of maps into every fibrant object. -/
private lemma weakEquivalence_iff_leftHomotopyRel_precomp
    (M : ModelCategory C) {X Y : C} (f : X ⟶ Y)
    (hX : letI := M; IsCofibrant X) (hY : letI := M; IsCofibrant Y) :
    let _ := M
    WeakEquivalence f ↔ ∀ (Z : C), IsFibrant Z →
      ((∀ (g₁ g₂ : Y ⟶ Z), LeftHomotopyRel (f ≫ g₁) (f ≫ g₂) →
          LeftHomotopyRel g₁ g₂) ∧
        (∀ g : X ⟶ Z, ∃ g' : Y ⟶ Z, LeftHomotopyRel (f ≫ g') g)) := by
  let _ := M
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  constructor
  · intro hf Z hZ
    let _ : WeakEquivalence f := hf
    let _ : IsFibrant Z := hZ
    exact (rightHomotopyClass_precomp_bijective_iff M f hX hY hZ).1
      (RightHomotopyClass.precomp_bijective_of_weakEquivalence Z f)
  · intro h
    rw [weakEquivalence_iff_isIso_map (weakEquivalences C).Q f]
    exact isIso_map_of_leftHomotopyRel_precomp M f hX hY h

private lemma modelCategory_eq_of_data
    (M₁ M₂ : ModelCategory C)
    (hF : M₁.categoryWithFibrations = M₂.categoryWithFibrations)
    (hC : M₁.categoryWithCofibrations = M₂.categoryWithCofibrations)
    (hW : M₁.categoryWithWeakEquivalences = M₂.categoryWithWeakEquivalences) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  cases hF
  cases hC
  cases hW
  rfl

private lemma categoryWithFibrations_eq
    (F₁ F₂ : CategoryWithFibrations C) (h : F₁.fibrations = F₂.fibrations) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  rfl

private lemma categoryWithCofibrations_eq
    (F₁ F₂ : CategoryWithCofibrations C) (h : F₁.cofibrations = F₂.cofibrations) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases h
  rfl

private lemma categoryWithWeakEquivalences_eq
    (W₁ W₂ : CategoryWithWeakEquivalences C)
    (h : W₁.weakEquivalences = W₂.weakEquivalences) : W₁ = W₂ := by
  cases W₁
  cases W₂
  cases h
  rfl

/-- Two model structures with the same cofibrations and weak equivalences coincide. -/
theorem modelCategory_eq_of_cofibrations_eq_weakEquivalences_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C)) :
    M₁ = M₂ := by
  have htc : (letI := M₁; trivialCofibrations C) =
      (letI := M₂; trivialCofibrations C) := by
    change (letI := M₁; cofibrations C ⊓ weakEquivalences C) =
      (letI := M₂; cofibrations C ⊓ weakEquivalences C)
    rw [hcof, hW]
  have hF : (letI := M₁; fibrations C) = (letI := M₂; fibrations C) := by
    calc
      (letI := M₁; fibrations C) = (letI := M₁; (trivialCofibrations C).rlp) := by
        let _ := M₁
        exact (trivialCofibrations_rlp C).symm
      _ = (letI := M₂; (trivialCofibrations C).rlp) := congrArg _ htc
      _ = (letI := M₂; fibrations C) := by
        let _ := M₂
        exact trivialCofibrations_rlp C
  exact modelCategory_eq_of_data M₁ M₂
    (categoryWithFibrations_eq _ _ hF)
    (categoryWithCofibrations_eq _ _ hcof)
    (categoryWithWeakEquivalences_eq _ _ hW)


private lemma trivialFibrations_eq_of_cofibrations_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C)) :
    (letI := M₁; trivialFibrations C) = (letI := M₂; trivialFibrations C) := by
  calc
    (letI := M₁; trivialFibrations C) = (letI := M₁; (cofibrations C).rlp) := by
      let _ := M₁
      exact (cofibrations_rlp C).symm
    _ = (letI := M₂; (cofibrations C).rlp) := congrArg _ hcof
    _ = (letI := M₂; trivialFibrations C) := by
      let _ := M₂
      exact cofibrations_rlp C

private lemma isCofibrant_iff_of_cofibrations_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C)) (X : C) :
    (letI := M₁; IsCofibrant X) ↔ (letI := M₂; IsCofibrant X) := by
  simp only [cofibration_iff]
  rw [hcof]

private lemma isFibrant_iff_of_fibrantObjects_eq
    (M₁ M₂ : ModelCategory C)
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X)) (X : C) :
    (letI := M₁; IsFibrant X) ↔ (letI := M₂; IsFibrant X) :=
  Iff.of_eq (congrFun hfib X)

/-- A very good cylinder for one structure is reused on the same precylinder for the
other structure. Only its weak-equivalence proof has to be rebuilt. -/
private lemma leftHomotopyRel_of_modelStructure
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (htf : (letI := M₁; trivialFibrations C) = (letI := M₂; trivialFibrations C))
    {X Y : C} (f g : X ⟶ Y) (hY₁ : letI := M₁; IsFibrant Y) :
    (letI := M₁; LeftHomotopyRel f g) → (letI := M₂; LeftHomotopyRel f g) := by
  intro h
  have hdata : ∃ (P : Precylinder X), Nonempty (P.LeftHomotopy f g) ∧
      (letI := M₁; cofibrations C P.i) ∧
      (letI := M₁; trivialFibrations C P.π) := by
    let _ := M₁
    let _ : IsFibrant Y := hY₁
    obtain ⟨P, hP, ⟨h⟩⟩ := h.exists_very_good_cylinder
    let _ : P.IsVeryGood := hP
    exact ⟨P.toPrecylinder, ⟨h⟩, by rw [← cofibration_iff]; infer_instance,
      mem_trivialFibrations P.π⟩
  obtain ⟨P, ⟨h⟩, hi₁, hπ₁⟩ := hdata
  have hπ₂ : (letI := M₂; trivialFibrations C P.π) := by rwa [← htf]
  have hi₂ : (letI := M₂; cofibrations C P.i) := by rwa [← hcof]
  let _ := M₂
  let P' : Cylinder X :=
    { toPrecylinder := P
      weakEquivalence_π := ⟨hπ₂.2⟩ }
  let _ : P'.IsVeryGood :=
    { cofibration_i := (cofibration_iff _).2 hi₂
      fibration_π := (fibration_iff _).2 hπ₂.1 }
  exact ⟨P', ⟨h⟩⟩

private lemma leftHomotopyRel_iff_modelStructure
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (htf : (letI := M₁; trivialFibrations C) = (letI := M₂; trivialFibrations C))
    {X Y : C} (f g : X ⟶ Y)
    (hY₁ : letI := M₁; IsFibrant Y) (hY₂ : letI := M₂; IsFibrant Y) :
    (letI := M₁; LeftHomotopyRel f g) ↔ (letI := M₂; LeftHomotopyRel f g) :=
  ⟨leftHomotopyRel_of_modelStructure M₁ M₂ hcof htf f g hY₁,
    leftHomotopyRel_of_modelStructure M₂ M₁ hcof.symm htf.symm f g hY₂⟩

private lemma weakEquivalence_of_modelStructure_of_isCofibrant
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (htf : (letI := M₁; trivialFibrations C) = (letI := M₂; trivialFibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X))
    {X Y : C} (f : X ⟶ Y)
    (hX₂ : letI := M₂; IsCofibrant X) (hY₂ : letI := M₂; IsCofibrant Y)
    (hf₂ : letI := M₂; WeakEquivalence f) :
    let _ := M₁
    WeakEquivalence f := by
  let _ := M₁
  have hX₁ : IsCofibrant X := (isCofibrant_iff_of_cofibrations_eq M₂ M₁ hcof.symm _).1 hX₂
  have hY₁ : IsCofibrant Y := (isCofibrant_iff_of_cofibrations_eq M₂ M₁ hcof.symm _).1 hY₂
  apply (weakEquivalence_iff_leftHomotopyRel_precomp M₁ f hX₁ hY₁).2
  intro Z hZ₁
  have hZ₂ : (letI := M₂; IsFibrant Z) :=
    (isFibrant_iff_of_fibrantObjects_eq M₁ M₂ hfib Z).1 hZ₁
  have h₂ := (weakEquivalence_iff_leftHomotopyRel_precomp M₂ f hX₂ hY₂).1 hf₂ Z hZ₂
  constructor
  · intro a b hab
    apply leftHomotopyRel_of_modelStructure M₂ M₁ hcof.symm htf.symm _ _ hZ₂
    apply h₂.1
    exact leftHomotopyRel_of_modelStructure M₁ M₂ hcof htf _ _ hZ₁ hab
  · intro a
    obtain ⟨b, hb⟩ := h₂.2 a
    exact ⟨b, leftHomotopyRel_of_modelStructure M₂ M₁ hcof.symm htf.symm _ _ hZ₂ hb⟩

private lemma weakEquivalence_of_modelStructure
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X))
    {X Y : C} (f : X ⟶ Y) :
    (letI := M₂; WeakEquivalence f) → (letI := M₁; WeakEquivalence f) := by
  intro hf
  have htf := trivialFibrations_eq_of_cofibrations_eq M₁ M₂ hcof
  have hres : ∃ (QX QY : C) (g : QX ⟶ QY) (pX : QX ⟶ X) (pY : QY ⟶ Y),
      g ≫ pY = pX ≫ f ∧
      (letI := M₂; IsCofibrant QX) ∧ (letI := M₂; IsCofibrant QY) ∧
      (letI := M₂; WeakEquivalence g) ∧
      (letI := M₂; trivialFibrations C pX) ∧
      (letI := M₂; trivialFibrations C pY) := by
    let _ := M₂
    exact ⟨CofibrantObject.HoCat.resolutionObj X, CofibrantObject.HoCat.resolutionObj Y,
      CofibrantObject.HoCat.resolutionMap f, CofibrantObject.HoCat.pResolutionObj X,
      CofibrantObject.HoCat.pResolutionObj Y, CofibrantObject.HoCat.resolutionMap_fac f,
      inferInstance, inferInstance,
      (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).2 hf,
      mem_trivialFibrations _, mem_trivialFibrations _⟩
  obtain ⟨QX, QY, g, pX, pY, hfac, hX₂, hY₂, hg₂, hpX₂, hpY₂⟩ := hres
  have hg₁ := weakEquivalence_of_modelStructure_of_isCofibrant
    M₁ M₂ hcof htf hfib g hX₂ hY₂ hg₂
  let _ := M₁
  have hpX₁ : trivialFibrations C pX := by rwa [htf]
  have hpY₁ : trivialFibrations C pY := by rwa [htf]
  let _ : WeakEquivalence g := hg₁
  let _ : WeakEquivalence pX := (weakEquivalence_iff pX).2 hpX₁.2
  let _ : WeakEquivalence pY := (weakEquivalence_iff pY).2 hpY₁.2
  apply (weakEquivalence_precomp_iff pX f).1
  rw [← hfac]
  infer_instance


/-- For maps into a common fibrant object, two model structures with the same cofibrations and
fibrant objects have the same left-homotopy relation. -/
theorem leftHomotopyRel_iff_of_cofibrations_eq_of_isFibrant_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X))
    {X Y : C} (f g : X ⟶ Y) (hY₁ : letI := M₁; IsFibrant Y) :
    (letI := M₁; LeftHomotopyRel f g) ↔ (letI := M₂; LeftHomotopyRel f g) :=
  leftHomotopyRel_iff_modelStructure M₁ M₂ hcof
    (trivialFibrations_eq_of_cofibrations_eq M₁ M₂ hcof) f g hY₁
    ((isFibrant_iff_of_fibrantObjects_eq M₁ M₂ hfib Y).1 hY₁)

/-- Two model structures with the same cofibrations and the same fibrant objects have the
same weak equivalences. -/
theorem weakEquivalences_eq_of_cofibrations_eq_of_isFibrant_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X)) :
    (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C) := by
  ext X Y f
  simp only [← weakEquivalence_iff]
  exact ⟨weakEquivalence_of_modelStructure M₂ M₁ hcof.symm hfib.symm f,
    weakEquivalence_of_modelStructure M₁ M₂ hcof hfib f⟩

/-- Two model structures with the same cofibrations and the same fibrant objects coincide. -/
theorem modelCategory_eq_of_cofibrations_eq_of_isFibrant_eq
    (M₁ M₂ : ModelCategory C)
    (hcof : (letI := M₁; cofibrations C) = (letI := M₂; cofibrations C))
    (hfib : (letI := M₁; fun X : C ↦ IsFibrant X) =
      (letI := M₂; fun X : C ↦ IsFibrant X)) :
    M₁ = M₂ :=
  modelCategory_eq_of_cofibrations_eq_weakEquivalences_eq M₁ M₂ hcof
    (weakEquivalences_eq_of_cofibrations_eq_of_isFibrant_eq M₁ M₂ hcof hfib)

end HomotopicalAlgebra
