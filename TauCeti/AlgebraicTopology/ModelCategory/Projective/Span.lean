/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Arrow
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# The projective model structure on spans

This file constructs the projective model structure on functors from the walking
span to a model category. Fibrations and weak equivalences are levelwise, while
cofibrations use the central component and the two relative latching maps.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective.Span

variable {C : Type u} [Category.{v} C]

/-- A noncentral vertex of the walking span. -/
abbrev tip (j : WalkingPair) : WalkingSpan := some j

/-- The leg of the walking span at a noncentral vertex. -/
abbrev leg (j : WalkingPair) : WalkingSpan.zero ⟶ tip j :=
  WidePushoutShape.Hom.init j

/-- The source of a relative latching map of a map of spans. -/
noncomputable abbrev latchingObj [HasPushouts C] (j : WalkingPair)
    {F G : WalkingSpan ⥤ C} (f : F ⟶ G) : C :=
  pushout (f.app WalkingSpan.zero) (F.map (leg j))

/-- A relative latching map of a map of spans. -/
noncomputable abbrev latchingMap [HasPushouts C] (j : WalkingPair)
    {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    latchingObj j f ⟶ G.obj (tip j) :=
  pushout.desc (G.map (leg j)) (f.app (tip j)) (f.naturality (leg j)).symm

@[simp, reassoc]
lemma inl_latchingMap [HasPushouts C] (j : WalkingPair)
    {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    pushout.inl (f.app WalkingSpan.zero) (F.map (leg j)) ≫ latchingMap j f =
      G.map (leg j) := by
  simp [latchingMap]

@[simp, reassoc]
lemma inr_latchingMap [HasPushouts C] (j : WalkingPair)
    {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    pushout.inr (f.app WalkingSpan.zero) (F.map (leg j)) ≫ latchingMap j f =
      f.app (tip j) := by
  simp [latchingMap]

/-- Cofibrations for the projective span construction, relative to `P`. -/
@[expose] def CofibrationLike (P : MorphismProperty C) [HasPushouts C] :
    MorphismProperty (WalkingSpan ⥤ C) :=
  fun _ _ f => P (f.app WalkingSpan.zero) ∧ ∀ j, P (latchingMap j f)

/-- The functor sending a map of spans to one of its relative latching maps. -/
@[expose] noncomputable def latchingFunctor [HasPushouts C] (j : WalkingPair) :
    Arrow (WalkingSpan ⥤ C) ⥤ Arrow C where
  obj f := Arrow.mk (latchingMap j f.hom)
  map {f g} φ := Arrow.homMk
    (pushout.map (f.hom.app WalkingSpan.zero) (f.left.map (leg j))
      (g.hom.app WalkingSpan.zero) (g.left.map (leg j))
      (φ.right.app WalkingSpan.zero) (φ.left.app (tip j))
      (φ.left.app WalkingSpan.zero)
      (congr_app φ.w WalkingSpan.zero) (φ.left.naturality (leg j)).symm)
    (φ.right.app (tip j)) (by
      apply pushout.hom_ext
      · simp [latchingMap, pushout.map]
      · simp only [Arrow.mk_right, Arrow.mk_left, Arrow.mk_hom,
          colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
          PushoutCocone.mk_ι_app, Category.assoc, colimit.ι_desc]
        exact congr_app φ.w (tip j))
  map_id f := by
    apply Arrow.hom_ext
    · -- Expose the left projection of `Arrow.homMk`.
      change pushout.map (f.hom.app WalkingSpan.zero) (f.left.map (leg j))
        (f.hom.app WalkingSpan.zero) (f.left.map (leg j))
        (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) = 𝟙 _
      apply pushout.hom_ext <;> simp
    · rfl
  map_comp {f g h} φ ψ := by
    apply Arrow.hom_ext
    · -- Expose the three left projections of `Arrow.homMk`.
      change pushout.map (f.hom.app WalkingSpan.zero) (f.left.map (leg j))
        (h.hom.app WalkingSpan.zero) (h.left.map (leg j))
        (φ.right.app WalkingSpan.zero ≫ ψ.right.app WalkingSpan.zero)
        (φ.left.app (tip j) ≫ ψ.left.app (tip j))
        (φ.left.app WalkingSpan.zero ≫ ψ.left.app WalkingSpan.zero)
        (congr_app (φ ≫ ψ).w WalkingSpan.zero)
        ((φ ≫ ψ).left.naturality (leg j)).symm =
        pushout.map (f.hom.app WalkingSpan.zero) (f.left.map (leg j))
          (g.hom.app WalkingSpan.zero) (g.left.map (leg j))
          (φ.right.app WalkingSpan.zero) (φ.left.app (tip j))
          (φ.left.app WalkingSpan.zero)
          (congr_app φ.w WalkingSpan.zero) (φ.left.naturality (leg j)).symm ≫
        pushout.map (g.hom.app WalkingSpan.zero) (g.left.map (leg j))
          (h.hom.app WalkingSpan.zero) (h.left.map (leg j))
          (ψ.right.app WalkingSpan.zero) (ψ.left.app (tip j))
          (ψ.left.app WalkingSpan.zero)
          (congr_app ψ.w WalkingSpan.zero) (ψ.left.naturality (leg j)).symm
      apply pushout.hom_ext <;> simp
    · rfl


/-- Lifting for the classes occurring in the projective span construction. -/
lemma hasLiftingProperty [HasPushouts C] (P Q : MorphismProperty C)
    [IsWeakFactorizationSystem P Q] {F G X Y : WalkingSpan ⥤ C}
    (i : F ⟶ G) (p : X ⟶ Y) (hi : CofibrationLike P i)
    (hp : Q.functorCategory WalkingSpan p) : HasLiftingProperty i p := by
  have hzero : HasLiftingProperty (i.app WalkingSpan.zero) (p.app WalkingSpan.zero) :=
    hasLiftingProperty_of_wfs _ _ hi.1 (hp WalkingSpan.zero)
  have hbranch (j : WalkingPair) :
      HasLiftingProperty (latchingMap j i) (p.app (tip j)) :=
    hasLiftingProperty_of_wfs _ _ (hi.2 j) (hp (tip j))
  constructor
  intro a b sq
  let sq₀ : CommSq (a.app WalkingSpan.zero) (i.app WalkingSpan.zero)
      (p.app WalkingSpan.zero) (b.app WalkingSpan.zero) :=
    ⟨congr_app sq.w WalkingSpan.zero⟩
  let l₀ : G.obj WalkingSpan.zero ⟶ X.obj WalkingSpan.zero := sq₀.lift
  let q (j : WalkingPair) : latchingObj j i ⟶ X.obj (tip j) :=
    pushout.desc (l₀ ≫ X.map (leg j)) (a.app (tip j)) (by
      rw [← Category.assoc, sq₀.fac_left]
      exact (a.naturality (leg j)).symm)
  have hq (j : WalkingPair) : q j ≫ p.app (tip j) = latchingMap j i ≫ b.app (tip j) := by
    apply pushout.hom_ext
    · simp only [← Category.assoc, q, latchingMap, pushout.inl_desc]
      rw [Category.assoc, p.naturality, ← Category.assoc, sq₀.fac_right]
      exact (b.naturality (leg j)).symm
    · simpa [q, latchingMap] using congr_app sq.w (tip j)
  let sq₁ (j : WalkingPair) : CommSq (q j) (latchingMap j i)
      (p.app (tip j)) (b.app (tip j)) := ⟨hq j⟩
  let l₁ (j : WalkingPair) : G.obj (tip j) ⟶ X.obj (tip j) := (sq₁ j).lift
  have hcomm (j : WalkingPair) : l₀ ≫ X.map (leg j) = G.map (leg j) ≫ l₁ j := by
    calc
      l₀ ≫ X.map (leg j) = pushout.inl (i.app WalkingSpan.zero) (F.map (leg j)) ≫ q j := by
        simp [q]
      _ = pushout.inl (i.app WalkingSpan.zero) (F.map (leg j)) ≫
          (latchingMap j i ≫ l₁ j) := by rw [(sq₁ j).fac_left]
      _ = G.map (leg j) ≫ l₁ j := by simp [latchingMap]
  have hi_app (j : WalkingPair) : i.app (tip j) ≫ l₁ j = a.app (tip j) := by
    calc
      i.app (tip j) ≫ l₁ j = pushout.inr (i.app WalkingSpan.zero) (F.map (leg j)) ≫
          (latchingMap j i ≫ l₁ j) := by simp [latchingMap]
      _ = pushout.inr (i.app WalkingSpan.zero) (F.map (leg j)) ≫ q j := by
        rw [(sq₁ j).fac_left]
      _ = a.app (tip j) := by simp [q]
  let l : G ⟶ X := spanHomMk l₀ (l₁ WalkingPair.left) (l₁ WalkingPair.right)
    (hcomm WalkingPair.left).symm (hcomm WalkingPair.right).symm
  exact CommSq.HasLift.mk'
    { l := l
      fac_left := by
        ext (_ | _ | _)
        · exact sq₀.fac_left
        · exact hi_app WalkingPair.left
        · exact hi_app WalkingPair.right
      fac_right := by
        ext (_ | _ | _)
        · exact sq₀.fac_right
        · exact (sq₁ WalkingPair.left).fac_right
        · exact (sq₁ WalkingPair.right).fac_right }


/-- The factorization used by both projective span WFSs. -/
noncomputable def factorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    MapFactorizationData (CofibrationLike P) (Q.functorCategory WalkingSpan) f := by
  let h₀ := factorizationData P Q (f.app WalkingSpan.zero)
  let q (j : WalkingPair) : pushout h₀.i (F.map (leg j)) ⟶ G.obj (tip j) :=
    pushout.desc (h₀.p ≫ G.map (leg j)) (f.app (tip j)) (by
      rw [← Category.assoc, h₀.fac]
      exact (f.naturality (leg j)).symm)
  let h₁ (j : WalkingPair) := factorizationData P Q (q j)
  let Z : WalkingSpan ⥤ C := span
    (pushout.inl h₀.i (F.map (leg WalkingPair.left)) ≫ (h₁ WalkingPair.left).i)
    (pushout.inl h₀.i (F.map (leg WalkingPair.right)) ≫ (h₁ WalkingPair.right).i)
  let i : F ⟶ Z := spanHomMk h₀.i
    (pushout.inr h₀.i (F.map (leg WalkingPair.left)) ≫ (h₁ WalkingPair.left).i)
    (pushout.inr h₀.i (F.map (leg WalkingPair.right)) ≫ (h₁ WalkingPair.right).i)
    (by
      simp only [Z, span_map_fst]
      rw [← Category.assoc, ← Category.assoc, pushout.condition])
    (by
      simp only [Z, span_map_snd]
      rw [← Category.assoc, ← Category.assoc, pushout.condition])
  let p : Z ⟶ G := spanHomMk h₀.p (h₁ WalkingPair.left).p (h₁ WalkingPair.right).p
    (by simp only [Z, span_map_fst]; simp [q, Category.assoc])
    (by simp only [Z, span_map_snd]; simp [q, Category.assoc])
  have hlatch_left : latchingMap WalkingPair.left i = (h₁ WalkingPair.left).i := by
    apply pushout.hom_ext
    · simp only [colimit.ι_desc, PushoutCocone.mk_pt, PushoutCocone.mk_ι_app]
      rfl
    · simp only [colimit.ι_desc, PushoutCocone.mk_pt, PushoutCocone.mk_ι_app]
      rfl
  have hlatch_right : latchingMap WalkingPair.right i = (h₁ WalkingPair.right).i := by
    apply pushout.hom_ext
    · simp only [colimit.ι_desc, PushoutCocone.mk_pt, PushoutCocone.mk_ι_app]
      rfl
    · simp only [colimit.ι_desc, PushoutCocone.mk_pt, PushoutCocone.mk_ι_app]
      rfl
  refine
    { Z := Z
      i := i
      p := p
      fac := ?_
      hi := ?_
      hp := ?_ }
  · ext (_ | _ | _)
    · exact h₀.fac
    · simp [i, p, q, spanHomMk, Category.assoc]
    · simp [i, p, q, spanHomMk, Category.assoc]
  · refine ⟨h₀.hi, fun j => ?_⟩
    cases j
    · rw [hlatch_left]
      exact (h₁ WalkingPair.left).hi
    · rw [hlatch_right]
      exact (h₁ WalkingPair.right).hi
  · rintro (_ | _ | _)
    · exact h₀.hp
    · exact (h₁ WalkingPair.left).hp
    · exact (h₁ WalkingPair.right).hp

/-- Factorization for the classes occurring in the projective span construction. -/
noncomputable instance hasFactorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] :
    HasFactorization (CofibrationLike P) (Q.functorCategory WalkingSpan) where
  nonempty_mapFactorizationData f := ⟨factorization P Q f⟩


instance functorCategory_hasTwoOutOfThreeProperty (W : MorphismProperty C)
    (J : Type*) [Category* J] [W.HasTwoOutOfThreeProperty] :
    (W.functorCategory J).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg j := W.comp_mem _ _ (hf j) (hg j)
  of_postcomp _ _ hg hfg j := W.of_postcomp _ _ (hg j) (hfg j)
  of_precomp _ _ hf hfg j := W.of_precomp _ _ (hf j) (hfg j)

/-- Retract stability of the central-component-and-latching definition. -/
noncomputable instance cofibrationLike_isStableUnderRetracts [HasPushouts C]
    (P : MorphismProperty C) [P.IsStableUnderRetracts] :
    (CofibrationLike P).IsStableUnderRetracts where
  of_retract h hg :=
    ⟨P.of_retract (h.map ((evaluation WalkingSpan C).obj WalkingSpan.zero)) hg.1,
      fun j => P.of_retract (Retract.map h (latchingFunctor j)) (hg.2 j)⟩

/-- The weak factorization system underlying the projective construction on spans. -/
noncomputable instance isWeakFactorizationSystem [HasPushouts C]
    (P Q : MorphismProperty C) [IsWeakFactorizationSystem P Q] :
    IsWeakFactorizationSystem (CofibrationLike P) (Q.functorCategory WalkingSpan) := by
  let _ : P.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs P Q]
    infer_instance
  let _ : Q.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs P Q]
    infer_instance
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hasLiftingProperty P Q i p hi hp)

/-- The central-component-and-latching formulation of a projective trivial cofibration. -/
lemma cofibrationLike_trivialCofibrations [ModelCategory C]
    {F G : WalkingSpan ⥤ C} (i : F ⟶ G) :
    CofibrationLike (trivialCofibrations C) i ↔
      CofibrationLike (cofibrations C) i ∧
        (weakEquivalences C).functorCategory WalkingSpan i := by
  have hinr (hi : trivialCofibrations C (i.app WalkingSpan.zero)) (j : WalkingPair) :
      trivialCofibrations C (pushout.inr (i.app WalkingSpan.zero) (F.map (leg j))) :=
    MorphismProperty.pushout_inr _ _ hi
  constructor
  · intro hi
    have hi_app (j : WalkingPair) : weakEquivalences C (i.app (tip j)) := by
      have hcomp := (weakEquivalences C).comp_mem
        (pushout.inr (i.app WalkingSpan.zero) (F.map (leg j))) (latchingMap j i)
        (hinr hi.1 j).2 (hi.2 j).2
      simpa using hcomp
    refine ⟨⟨hi.1.1, fun j => (hi.2 j).1⟩, ?_⟩
    rintro (_ | _ | _)
    · exact hi.1.2
    · exact hi_app WalkingPair.left
    · exact hi_app WalkingPair.right
  · rintro ⟨hi, hwi⟩
    refine ⟨⟨hi.1, hwi WalkingSpan.zero⟩, fun j => ⟨hi.2 j, ?_⟩⟩
    have hcomp : weakEquivalences C
        (pushout.inr (i.app WalkingSpan.zero) (F.map (leg j)) ≫ latchingMap j i) := by
      simpa using hwi (tip j)
    exact (weakEquivalences C).of_precomp _ _
      (hinr ⟨hi.1, hwi WalkingSpan.zero⟩ j).2 hcomp

lemma functorCategory_inf (P Q : MorphismProperty C) (J : Type*) [Category* J]
    {X Y : J ⥤ C} (f : X ⟶ Y) :
    (P ⊓ Q).functorCategory J f ↔ (P.functorCategory J ⊓ Q.functorCategory J) f := by
  constructor
  · intro h
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  · rintro ⟨hP, hQ⟩ j
    exact ⟨hP j, hQ j⟩

/-- Levelwise fibrations for the projective model structure on spans. -/
@[instance_reducible] def categoryWithFibrations [ModelCategory C] :
    CategoryWithFibrations (WalkingSpan ⥤ C) where
  fibrations := (fibrations C).functorCategory WalkingSpan

/-- Central-component-and-latching cofibrations for the projective span structure. -/
@[instance_reducible] def categoryWithCofibrations [ModelCategory C] :
    CategoryWithCofibrations (WalkingSpan ⥤ C) where
  cofibrations := CofibrationLike (cofibrations C)

/-- Levelwise weak equivalences for the projective model structure on spans. -/
@[instance_reducible] def categoryWithWeakEquivalences [ModelCategory C] :
    CategoryWithWeakEquivalences (WalkingSpan ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory WalkingSpan

/-- The projective model structure on spans in a model category. -/
@[instance_reducible] noncomputable def modelCategory [ModelCategory C] :
    ModelCategory (WalkingSpan ⥤ C) := by
  let hfib : CategoryWithFibrations (WalkingSpan ⥤ C) := categoryWithFibrations (C := C)
  let hcof : CategoryWithCofibrations (WalkingSpan ⥤ C) := categoryWithCofibrations (C := C)
  let hwe : CategoryWithWeakEquivalences (WalkingSpan ⥤ C) :=
    categoryWithWeakEquivalences (C := C)
  exact @HomotopicalAlgebra.ModelCategory.mk' (WalkingSpan ⥤ C) _
    hfib hcof hwe (by infer_instance) (by infer_instance)
    (by
      change (weakEquivalences C).functorCategory WalkingSpan |>.HasTwoOutOfThreeProperty
      infer_instance)
    (by
      let heq : @trivialFibrations (WalkingSpan ⥤ C) _ hfib hwe =
          (trivialFibrations C).functorCategory WalkingSpan := by
        ext F G p
        exact (functorCategory_inf (fibrations C) (weakEquivalences C) WalkingSpan p).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (cofibrations C)) ((trivialFibrations C).functorCategory WalkingSpan)))
    (by
      let heq : @trivialCofibrations (WalkingSpan ⥤ C) _ hcof hwe =
          CofibrationLike (trivialCofibrations C) := by
        ext F G i
        exact (cofibrationLike_trivialCofibrations i).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (trivialCofibrations C)) ((fibrations C).functorCategory WalkingSpan)))


noncomputable section

section LevelwiseCharacterizations

variable [ModelCategory C]

local instance : ModelCategory (WalkingSpan ⥤ C) := modelCategory

/-- Fibrations in the projective span structure are levelwise. -/
theorem fibration_iff {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    Fibration f ↔ ∀ j, Fibration (f.app j) := by
  simp only [_root_.HomotopicalAlgebra.fibration_iff]
  rfl

/-- Weak equivalences in the projective span structure are levelwise. -/
theorem weakEquivalence_iff {F G : WalkingSpan ⥤ C} (f : F ⟶ G) :
    WeakEquivalence f ↔ ∀ j, WeakEquivalence (f.app j) := by
  simp only [_root_.HomotopicalAlgebra.weakEquivalence_iff]
  rfl

end LevelwiseCharacterizations

end

/-- The constant initial span. -/
noncomputable abbrev initialDiagram [HasInitial C] : WalkingSpan ⥤ C :=
  (Functor.const WalkingSpan).obj (⊥_ C)

/-- The unique map from the constant initial span, with its components chosen explicitly. -/
noncomputable def initialMap [HasInitial C] (F : WalkingSpan ⥤ C) :
    initialDiagram (C := C) ⟶ F where
  app X := initial.to (F.obj X)

noncomputable section

section Cofibrant

variable [ModelCategory C]

local instance : ModelCategory (WalkingSpan ⥤ C) := modelCategory

/-- A span is projectively cofibrant exactly when its three objects are cofibrant and its two
legs are cofibrations. -/
theorem isCofibrant_iff (F : WalkingSpan ⥤ C) :
    IsCofibrant F ↔
      IsCofibrant (F.obj WalkingSpan.zero) ∧
      IsCofibrant (F.obj WalkingSpan.left) ∧
      IsCofibrant (F.obj WalkingSpan.right) ∧
      Cofibration (F.map WalkingSpan.Hom.fst) ∧
      Cofibration (F.map WalkingSpan.Hom.snd) := by
  have hlatch (j : WalkingPair) : cofibrations C (latchingMap j (initialMap F)) ↔
      cofibrations C (F.map (leg j)) := by
    let _ : IsIso ((initialDiagram (C := C)).map (leg j)) := by
      dsimp [initialDiagram]
      infer_instance
    calc
      cofibrations C (latchingMap j (initialMap F)) ↔
          cofibrations C (pushout.inl ((initialMap F).app WalkingSpan.zero)
            ((initialDiagram (C := C)).map (leg j)) ≫ latchingMap j (initialMap F)) :=
        (cancel_left_of_respectsIso (cofibrations C) _ _).symm
      _ ↔ cofibrations C (F.map (leg j)) := by rw [inl_latchingMap]
  rw [isCofibrant_iff_of_isInitial (initialMap F)
    (Functor.isInitialConst WalkingSpan initialIsInitial)]
  simp only [cofibration_iff]
  change CofibrationLike (cofibrations C) (initialMap F) ↔ _
  constructor
  · intro h
    have hleft : cofibrations C (F.map WalkingSpan.Hom.fst) := (hlatch WalkingPair.left).1
      (h.2 WalkingPair.left)
    have hright : cofibrations C (F.map WalkingSpan.Hom.snd) := (hlatch WalkingPair.right).1
      (h.2 WalkingPair.right)
    have hFL : cofibrations C (initial.to (F.obj WalkingSpan.zero) ≫
        F.map WalkingSpan.Hom.fst) := (cofibrations C).comp_mem _ _ h.1 hleft
    have hFR : cofibrations C (initial.to (F.obj WalkingSpan.zero) ≫
        F.map WalkingSpan.Hom.snd) := (cofibrations C).comp_mem _ _ h.1 hright
    exact ⟨h.1, by simpa using hFL, by simpa using hFR, hleft, hright⟩
  · rintro ⟨hzero, _, _, hleft, hright⟩
    refine ⟨hzero, fun j => ?_⟩
    cases j
    · exact (hlatch WalkingPair.left).2 hleft
    · exact (hlatch WalkingPair.right).2 hright

end Cofibrant

end

end HomotopicalAlgebra.Projective.Span
