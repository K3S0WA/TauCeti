/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# The projective model structure on arrows

This file constructs the projective (equivalently, Reedy) model structure on the
arrow category of a model category. Weak equivalences and fibrations are
levelwise. A map is a cofibration when its source component and its relative
latching map are cofibrations.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

namespace Arrow

/-- The source of the relative latching map of a map of arrows. -/
noncomputable abbrev latchingObj [HasPushouts C] {A B : _root_.CategoryTheory.Arrow C}
    (f : A ⟶ B) : C :=
  pushout f.left A.hom

/-- The relative latching map of a map of arrows. -/
noncomputable abbrev latchingMap [HasPushouts C] {A B : _root_.CategoryTheory.Arrow C}
    (f : A ⟶ B) : latchingObj f ⟶ B.right :=
  pushout.desc B.hom f.right f.w

@[simp, reassoc]
lemma inl_latchingMap [HasPushouts C] {A B : _root_.CategoryTheory.Arrow C}
    (f : A ⟶ B) : pushout.inl f.left A.hom ≫ latchingMap f = B.hom := by
  simp [latchingMap]

@[simp, reassoc]
lemma inr_latchingMap [HasPushouts C] {A B : _root_.CategoryTheory.Arrow C}
    (f : A ⟶ B) : pushout.inr f.left A.hom ≫ latchingMap f = f.right := by
  simp [latchingMap]

/-- Cofibrations for the projective model structure on arrows, relative to a
class `P` in the base category. -/
@[expose] def CofibrationLike (P : MorphismProperty C) [HasPushouts C] :
    MorphismProperty (_root_.CategoryTheory.Arrow C) :=
  fun _ _ f => P f.left ∧ P (latchingMap f)

/-- The functor sending a map of arrows to its relative latching map. -/
@[expose] noncomputable def latchingFunctor [HasPushouts C] :
    _root_.CategoryTheory.Arrow (_root_.CategoryTheory.Arrow C) ⥤
      _root_.CategoryTheory.Arrow C where
  obj f := _root_.CategoryTheory.Arrow.mk (latchingMap f.hom)
  map {f g} φ := _root_.CategoryTheory.Arrow.homMk
    (pushout.map f.hom.left f.left.hom g.hom.left g.left.hom
      φ.right.left φ.left.right φ.left.left
      (congr_arg CommaMorphism.left φ.w)
      φ.left.w)
    φ.right.right (by
      apply pushout.hom_ext
      · simp [latchingMap, latchingObj, pushout.map]
      · simp only [_root_.CategoryTheory.Arrow.mk_right,
          _root_.CategoryTheory.Arrow.mk_left, _root_.CategoryTheory.Arrow.mk_hom,
          colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
          PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc]
        exact congr_arg CommaMorphism.right φ.w)
  map_id f := by
    apply _root_.CategoryTheory.Arrow.hom_ext
    · -- Expose the left projection of `Arrow.homMk`.
      change pushout.map f.hom.left f.left.hom f.hom.left f.left.hom
        (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) = 𝟙 _
      apply pushout.hom_ext <;> simp
    · rfl
  map_comp {f g h} φ ψ := by
    apply _root_.CategoryTheory.Arrow.hom_ext
    · -- Expose the three left projections of `Arrow.homMk`.
      change pushout.map f.hom.left f.left.hom h.hom.left h.left.hom
        (φ.right.left ≫ ψ.right.left) (φ.left.right ≫ ψ.left.right)
        (φ.left.left ≫ ψ.left.left)
        (congr_arg CommaMorphism.left (φ ≫ ψ).w) (φ ≫ ψ).left.w =
        pushout.map f.hom.left f.left.hom g.hom.left g.left.hom
          φ.right.left φ.left.right φ.left.left
          (congr_arg CommaMorphism.left φ.w) φ.left.w ≫
        pushout.map g.hom.left g.left.hom h.hom.left h.left.hom
          ψ.right.left ψ.left.right ψ.left.left
          (congr_arg CommaMorphism.left ψ.w) ψ.left.w
      apply pushout.hom_ext <;> simp
    · rfl


/-- The compatible target component of a lift of arrows, once its source component is given. -/
structure RightLift {A B X Y : _root_.CategoryTheory.Arrow C} (i : A ⟶ B) (p : X ⟶ Y)
    (a : A ⟶ X) (b : B ⟶ Y) (l₀ : B.left ⟶ X.left) where
  right : B.right ⟶ X.right
  comm : l₀ ≫ X.hom = B.hom ≫ right
  fac_left : i.right ≫ right = a.right
  fac_right : right ≫ p.right = b.right

/-- Construct the target component of a lift from a lift of the source square. -/
noncomputable def rightLift [HasPushouts C] (P Q : MorphismProperty C)
    [IsWeakFactorizationSystem P Q] {A B X Y : _root_.CategoryTheory.Arrow C}
    (i : A ⟶ B) (p : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y) (sq : CommSq a i p b)
    (hi : P (latchingMap i)) (hp : Q p.right) (l₀ : B.left ⟶ X.left)
    (hl₀i : i.left ≫ l₀ = a.left) (hl₀p : l₀ ≫ p.left = b.left) :
    RightLift i p a b l₀ := by
  have hlatch : HasLiftingProperty (latchingMap i) p.right :=
    hasLiftingProperty_of_wfs _ _ hi hp
  let q : latchingObj i ⟶ X.right :=
    pushout.desc (l₀ ≫ X.hom) a.right (by
      rw [← Category.assoc, hl₀i]
      exact a.w)
  have hq : q ≫ p.right = latchingMap i ≫ b.right := by
    apply pushout.hom_ext
    · simp only [← Category.assoc, q, latchingMap, pushout.inl_desc]
      rw [Category.assoc, ← p.w, ← Category.assoc, hl₀p]
      exact b.w
    · simpa [q, latchingMap] using congr_arg CommaMorphism.right sq.w
  let sq₁ : CommSq q (latchingMap i) p.right b.right := ⟨hq⟩
  let l₁ : B.right ⟶ X.right := sq₁.lift
  have hcomm : l₀ ≫ X.hom = B.hom ≫ l₁ := by
    calc
      l₀ ≫ X.hom = pushout.inl i.left A.hom ≫ q := by simp [q]
      _ = pushout.inl i.left A.hom ≫ (latchingMap i ≫ l₁) := by rw [sq₁.fac_left]
      _ = B.hom ≫ l₁ := by simp [latchingMap]
  have hi_right : i.right ≫ l₁ = a.right := by
    calc
      i.right ≫ l₁ = pushout.inr i.left A.hom ≫ (latchingMap i ≫ l₁) := by
        simp [latchingMap]
      _ = pushout.inr i.left A.hom ≫ q := by rw [sq₁.fac_left]
      _ = a.right := by simp [q]
  exact
    { right := l₁
      comm := hcomm
      fac_left := hi_right
      fac_right := sq₁.fac_right }

/-- Lifting for the classes occurring in the projective arrow construction. -/
lemma hasLiftingProperty [HasPushouts C] (P Q : MorphismProperty C)
    [IsWeakFactorizationSystem P Q] {A B X Y : _root_.CategoryTheory.Arrow C}
    (i : A ⟶ B) (p : X ⟶ Y) (hi : CofibrationLike P i)
    (hp : Q.arrow p) : HasLiftingProperty i p := by
  have hleft : HasLiftingProperty i.left p.left :=
    hasLiftingProperty_of_wfs _ _ hi.1 hp.1
  constructor
  intro a b sq
  let sq₀ : CommSq a.left i.left p.left b.left :=
    ⟨congr_arg CommaMorphism.left sq.w⟩
  let l := rightLift P Q i p a b sq hi.2 hp.2 sq₀.lift sq₀.fac_left sq₀.fac_right
  exact CommSq.HasLift.mk'
    { l := _root_.CategoryTheory.Arrow.homMk sq₀.lift l.right l.comm
      fac_left := by
        apply _root_.CategoryTheory.Arrow.hom_ext
        · exact sq₀.fac_left
        · exact l.fac_left
      fac_right := by
        apply _root_.CategoryTheory.Arrow.hom_ext
        · exact sq₀.fac_right
        · exact l.fac_right }


/-- The two-stage factorization with a prescribed factorization of the source component. -/
@[expose, reducible] noncomputable def factorizationOfLeft [HasPushouts C]
    (P Q : MorphismProperty C)
    [HasFactorization P Q] {A B : _root_.CategoryTheory.Arrow C} (f : A ⟶ B)
    (h₀ : MapFactorizationData P Q f.left) :
    MapFactorizationData (CofibrationLike P) Q.arrow f := by
  let q : pushout h₀.i A.hom ⟶ B.right :=
    pushout.desc (h₀.p ≫ B.hom) f.right (by
      rw [← Category.assoc, h₀.fac]
      exact f.w)
  let h₁ := factorizationData P Q q
  let Z : _root_.CategoryTheory.Arrow C :=
    _root_.CategoryTheory.Arrow.mk (pushout.inl h₀.i A.hom ≫ h₁.i)
  let i : A ⟶ Z := _root_.CategoryTheory.Arrow.homMk h₀.i
    (pushout.inr h₀.i A.hom ≫ h₁.i) (by
      simp only [Z, _root_.CategoryTheory.Arrow.mk_hom]
      rw [← Category.assoc, ← Category.assoc, pushout.condition])
  let p : Z ⟶ B := _root_.CategoryTheory.Arrow.homMk h₀.p h₁.p (by
    simp only [Z]
    simp [q])
  have hlatch : latchingMap i = h₁.i := by
    apply pushout.hom_ext <;>
      simp [latchingMap, i, Z, _root_.CategoryTheory.Arrow.homMk]
  refine
    { Z := Z
      i := i
      p := p
      fac := ?_
      hi := ?_
      hp := ?_ }
  · apply _root_.CategoryTheory.Arrow.hom_ext
    · exact h₀.fac
    · dsimp [i, p]
      rw [Category.assoc, h₁.fac]
      simp [q]
  · exact ⟨h₀.hi, by rw [hlatch]; exact h₁.hi⟩
  · exact ⟨h₀.hp, h₁.hp⟩

/-- The two-stage factorization used by both projective arrow WFSs. -/
noncomputable def factorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] {A B : _root_.CategoryTheory.Arrow C} (f : A ⟶ B) :
    MapFactorizationData (CofibrationLike P) Q.arrow f :=
  factorizationOfLeft P Q f (factorizationData P Q f.left)

/-- Factorization for the classes occurring in the projective arrow construction. -/
noncomputable instance hasFactorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] : HasFactorization (CofibrationLike P) Q.arrow where
  nonempty_mapFactorizationData f := ⟨factorization P Q f⟩


instance arrow_isStableUnderRetracts (W : MorphismProperty C)
    [W.IsStableUnderRetracts] : W.arrow.IsStableUnderRetracts where
  of_retract h hf :=
    ⟨W.of_retract (h.map _root_.CategoryTheory.Arrow.leftFunc) hf.1,
      W.of_retract (h.map _root_.CategoryTheory.Arrow.rightFunc) hf.2⟩

instance arrow_hasTwoOutOfThreeProperty (W : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] : W.arrow.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := ⟨W.comp_mem _ _ hf.1 hg.1, W.comp_mem _ _ hf.2 hg.2⟩
  of_postcomp _ _ hg hfg :=
    ⟨W.of_postcomp _ _ hg.1 hfg.1, W.of_postcomp _ _ hg.2 hfg.2⟩
  of_precomp _ _ hf hfg :=
    ⟨W.of_precomp _ _ hf.1 hfg.1, W.of_precomp _ _ hf.2 hfg.2⟩

/-- Retract stability of the source-and-latching definition. -/
noncomputable instance cofibrationLike_isStableUnderRetracts [HasPushouts C]
    (P : MorphismProperty C) [P.IsStableUnderRetracts] :
    (CofibrationLike P).IsStableUnderRetracts where
  of_retract h hg :=
    ⟨P.of_retract (h.map _root_.CategoryTheory.Arrow.leftFunc) hg.1,
      P.of_retract (Retract.map h (latchingFunctor (C := C))) hg.2⟩

/-- The weak factorization system underlying the projective construction on arrows. -/
noncomputable instance isWeakFactorizationSystem [HasPushouts C]
    (P Q : MorphismProperty C) [IsWeakFactorizationSystem P Q] :
    IsWeakFactorizationSystem (CofibrationLike P) Q.arrow := by
  let _ : P.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs P Q]
    infer_instance
  let _ : Q.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs P Q]
    infer_instance
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hasLiftingProperty P Q i p hi hp)


/-- The source-and-latching formulation of a projective trivial cofibration. -/
lemma cofibrationLike_trivialCofibrations [ModelCategory C]
    {A B : _root_.CategoryTheory.Arrow C} (i : A ⟶ B) :
    CofibrationLike (trivialCofibrations C) i ↔
      CofibrationLike (cofibrations C) i ∧ (weakEquivalences C).arrow i := by
  constructor
  · intro hi
    have hinr : trivialCofibrations C (pushout.inr i.left A.hom) :=
      MorphismProperty.pushout_inr _ _ hi.1
    have hiright : weakEquivalences C i.right := by
      have hcomp := (weakEquivalences C).comp_mem
        (pushout.inr i.left A.hom) (latchingMap i) hinr.2 hi.2.2
      simpa using hcomp
    exact ⟨⟨hi.1.1, hi.2.1⟩, hi.1.2, hiright⟩
  · rintro ⟨hi, hwi⟩
    have hinr : trivialCofibrations C (pushout.inr i.left A.hom) :=
      MorphismProperty.pushout_inr _ _ ⟨hi.1, hwi.1⟩
    have hcomp : weakEquivalences C (pushout.inr i.left A.hom ≫ latchingMap i) := by
      simpa using hwi.2
    exact ⟨⟨hi.1, hwi.1⟩,
      ⟨hi.2, (weakEquivalences C).of_precomp _ _ hinr.2 hcomp⟩⟩

lemma arrow_inf (P Q : MorphismProperty C) {A B : _root_.CategoryTheory.Arrow C}
    (f : A ⟶ B) : (P ⊓ Q).arrow f ↔ (P.arrow ⊓ Q.arrow) f := by
  constructor
  · rintro ⟨⟨hPl, hQl⟩, ⟨hPr, hQr⟩⟩
    exact ⟨⟨hPl, hPr⟩, ⟨hQl, hQr⟩⟩
  · rintro ⟨⟨hPl, hPr⟩, ⟨hQl, hQr⟩⟩
    exact ⟨⟨hPl, hQl⟩, ⟨hPr, hQr⟩⟩

/-- Levelwise fibrations for the projective model structure on arrows. -/
@[instance_reducible] def categoryWithFibrations [ModelCategory C] :
    CategoryWithFibrations (_root_.CategoryTheory.Arrow C) where
  fibrations := (fibrations C).arrow

/-- Source-and-latching cofibrations for the projective model structure on arrows. -/
@[instance_reducible] def categoryWithCofibrations [ModelCategory C] :
    CategoryWithCofibrations (_root_.CategoryTheory.Arrow C) where
  cofibrations := CofibrationLike (cofibrations C)

/-- Levelwise weak equivalences for the projective model structure on arrows. -/
@[instance_reducible] def categoryWithWeakEquivalences [ModelCategory C] :
    CategoryWithWeakEquivalences (_root_.CategoryTheory.Arrow C) where
  weakEquivalences := (weakEquivalences C).arrow

/-- The projective model structure on the arrow category of a model category. -/
@[instance_reducible] noncomputable def modelCategory [ModelCategory C] :
    ModelCategory (_root_.CategoryTheory.Arrow C) := by
  let hfib : CategoryWithFibrations (_root_.CategoryTheory.Arrow C) :=
    categoryWithFibrations (C := C)
  let hcof : CategoryWithCofibrations (_root_.CategoryTheory.Arrow C) :=
    categoryWithCofibrations (C := C)
  let hwe : CategoryWithWeakEquivalences (_root_.CategoryTheory.Arrow C) :=
    categoryWithWeakEquivalences (C := C)
  exact @HomotopicalAlgebra.ModelCategory.mk' (_root_.CategoryTheory.Arrow C) _
    hfib hcof hwe (by infer_instance) (by infer_instance)
    (by
      change (weakEquivalences C).arrow.HasTwoOutOfThreeProperty
      infer_instance)
    (by
      let heq : @trivialFibrations (_root_.CategoryTheory.Arrow C) _ hfib hwe =
          (trivialFibrations C).arrow := by
        ext A B p
        exact (arrow_inf (fibrations C) (weakEquivalences C) p).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (cofibrations C)) (trivialFibrations C).arrow))
    (by
      let heq : @trivialCofibrations (_root_.CategoryTheory.Arrow C) _ hcof hwe =
          CofibrationLike (trivialCofibrations C) := by
        ext A B i
        exact (cofibrationLike_trivialCofibrations i).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (trivialCofibrations C)) (fibrations C).arrow))


noncomputable section

section Characterizations

variable [ModelCategory C]

local instance : ModelCategory (_root_.CategoryTheory.Arrow C) := modelCategory

/-- A map of arrows is a projective cofibration exactly when its source component and its actual
relative pushout-latching map are cofibrations. -/
theorem cofibration_iff {A B : _root_.CategoryTheory.Arrow C} (f : A ⟶ B) :
    Cofibration f ↔ Cofibration f.left ∧ Cofibration (latchingMap f) := by
  simp only [_root_.HomotopicalAlgebra.cofibration_iff]
  rfl

/-- Fibrations in the projective arrow structure are levelwise. -/
theorem fibration_iff {A B : _root_.CategoryTheory.Arrow C} (f : A ⟶ B) :
    Fibration f ↔ Fibration f.left ∧ Fibration f.right := by
  simp only [_root_.HomotopicalAlgebra.fibration_iff]
  rfl

/-- Weak equivalences in the projective arrow structure are levelwise. -/
theorem weakEquivalence_iff {A B : _root_.CategoryTheory.Arrow C} (f : A ⟶ B) :
    WeakEquivalence f ↔ WeakEquivalence f.left ∧ WeakEquivalence f.right := by
  simp only [_root_.HomotopicalAlgebra.weakEquivalence_iff]
  rfl

end Characterizations

end

end Arrow

end HomotopicalAlgebra.Projective
