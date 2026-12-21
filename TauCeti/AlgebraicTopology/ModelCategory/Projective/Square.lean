/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Square

/-!
# The projective model structure on commutative squares

This file constructs the projective model structure on commutative squares in a
model category directly from its weak factorization systems. Fibrations and weak
equivalences are levelwise. Cofibrations use the top-left component and the
relative latching maps at the other three vertices.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective.Square

variable {C : Type u} [Category.{v} C]

/-- The arrow at the top of a commutative square. -/
@[expose, reducible, simps] def topArrowFunctor : _root_.CategoryTheory.Square C ⥤ Arrow C where
  obj sq := Arrow.mk sq.f₁₂
  map φ := Arrow.homMk φ.τ₁ φ.τ₂ φ.comm₁₂.symm

/-- The arrow at the left of a commutative square. -/
@[expose, reducible, simps] def leftArrowFunctor : _root_.CategoryTheory.Square C ⥤ Arrow C where
  obj sq := Arrow.mk sq.f₁₃
  map φ := Arrow.homMk φ.τ₁ φ.τ₃ φ.comm₁₃.symm

/-- The span formed by the top-left object and its two immediate successors. -/
@[expose, reducible, simps] def topLeftSpan :
    _root_.CategoryTheory.Square C ⥤ (WalkingSpan ⥤ C) where
  obj sq := span sq.f₁₂ sq.f₁₃
  map φ := spanHomMk φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂ φ.comm₁₃
  map_id sq := by ext (_ | _ | _) <;> rfl
  map_comp φ ψ := by ext (_ | _ | _) <;> rfl

/-- The object below the top-left object and its two immediate successors. -/
noncomputable abbrev bottomObj (sq : _root_.CategoryTheory.Square C) [HasPushouts C] : C :=
  pushout sq.f₁₂ sq.f₁₃

/-- The canonical map from `bottomObj` to the bottom-right object. -/
noncomputable abbrev bottomMap (sq : _root_.CategoryTheory.Square C) [HasPushouts C] :
    bottomObj sq ⟶ sq.X₄ :=
  pushout.desc sq.f₂₄ sq.f₃₄ sq.fac

/-- The functorial map between the `bottomObj` objects induced by a map of squares. -/
noncomputable abbrev bottomMapMap [HasPushouts C]
    {sq sq' : _root_.CategoryTheory.Square C} (φ : sq ⟶ sq') :
    bottomObj sq ⟶ bottomObj sq' :=
  pushout.map sq.f₁₂ sq.f₁₃ sq'.f₁₂ sq'.f₁₃ φ.τ₂ φ.τ₃ φ.τ₁ φ.comm₁₂.symm φ.comm₁₃.symm

@[simp, reassoc]
lemma inl_bottomMap (sq : _root_.CategoryTheory.Square C) [HasPushouts C] :
    pushout.inl sq.f₁₂ sq.f₁₃ ≫ bottomMap sq = sq.f₂₄ := by
  simp [bottomMap]

@[simp, reassoc]
lemma inr_bottomMap (sq : _root_.CategoryTheory.Square C) [HasPushouts C] :
    pushout.inr sq.f₁₂ sq.f₁₃ ≫ bottomMap sq = sq.f₃₄ := by
  simp [bottomMap]

@[simp, reassoc]
lemma inl_bottomMapMap [HasPushouts C] {sq sq' : _root_.CategoryTheory.Square C}
    (φ : sq ⟶ sq') : pushout.inl sq.f₁₂ sq.f₁₃ ≫ bottomMapMap φ =
      φ.τ₂ ≫ pushout.inl sq'.f₁₂ sq'.f₁₃ := by
  simp [bottomMapMap, pushout.map]

@[simp, reassoc]
lemma inr_bottomMapMap [HasPushouts C] {sq sq' : _root_.CategoryTheory.Square C}
    (φ : sq ⟶ sq') : pushout.inr sq.f₁₂ sq.f₁₃ ≫ bottomMapMap φ =
      φ.τ₃ ≫ pushout.inr sq'.f₁₂ sq'.f₁₃ := by
  simp [bottomMapMap, pushout.map]

/-- The arrow from `bottomObj` to the bottom-right object, as a functor. -/
@[expose, reducible] noncomputable def bottomArrowFunctor [HasPushouts C] :
    _root_.CategoryTheory.Square C ⥤ Arrow C where
  obj sq := Arrow.mk (bottomMap sq)
  map {sq sq'} φ := Arrow.homMk (bottomMapMap φ) φ.τ₄ (by
    apply pushout.hom_ext
    · simp [bottomMap, bottomMapMap, pushout.map]
    · simp [bottomMap, bottomMapMap, pushout.map])
  map_id sq := by
    apply Arrow.hom_ext
    · -- Expose the left projection of `Arrow.homMk`.
      change bottomMapMap (𝟙 sq) = 𝟙 _
      apply pushout.hom_ext <;> simp [bottomMapMap]
    · rfl
  map_comp {sq sq' sq''} φ ψ := by
    apply Arrow.hom_ext
    · -- Expose the three left projections of `Arrow.homMk`.
      change bottomMapMap (φ ≫ ψ) = bottomMapMap φ ≫ bottomMapMap ψ
      apply pushout.hom_ext <;> simp [bottomMapMap]
    · rfl

/-- The relative latching map at the top-right vertex. -/
noncomputable abbrev topLatchingMap [HasPushouts C]
    {sq sq' : _root_.CategoryTheory.Square C} (φ : sq ⟶ sq') :=
  Arrow.latchingMap ((topArrowFunctor (C := C)).map φ)

/-- The relative latching map at the bottom-left vertex. -/
noncomputable abbrev leftLatchingMap [HasPushouts C]
    {sq sq' : _root_.CategoryTheory.Square C} (φ : sq ⟶ sq') :=
  Arrow.latchingMap ((leftArrowFunctor (C := C)).map φ)

/-- The relative latching map at the bottom-right vertex. -/
noncomputable abbrev bottomLatchingMap [HasPushouts C]
    {sq sq' : _root_.CategoryTheory.Square C} (φ : sq ⟶ sq') :=
  Arrow.latchingMap ((bottomArrowFunctor (C := C)).map φ)

lemma bottomMapMap_eq_colim_map [HasPushouts C]
    {sq sq' : _root_.CategoryTheory.Square C} (φ : sq ⟶ sq') :
    bottomMapMap φ = colim.map ((topLeftSpan (C := C)).map φ) := by
  apply pushout.hom_ext <;> simp [topLeftSpan, bottomMapMap, pushout.map]

/-- Pushout preserves the cofibrations of the projective span structure. -/
lemma cofibration_colim [ModelCategory C] {F G : WalkingSpan ⥤ C} (f : F ⟶ G)
    (hf : Span.CofibrationLike (cofibrations C) f) : cofibrations C (colim.map f) := by
  rw [← trivialFibrations_llp]
  intro X Y p hp
  rw [(colimConstAdj (J := WalkingSpan) (C := C)).hasLiftingProperty_iff]
  exact Span.hasLiftingProperty (cofibrations C) (trivialFibrations C) f
    ((Functor.const WalkingSpan).map p) hf (fun _ => hp)

/-- Pushout preserves the trivial cofibrations of the projective span structure. -/
lemma trivialCofibration_colim [ModelCategory C] {F G : WalkingSpan ⥤ C} (f : F ⟶ G)
    (hf : Span.CofibrationLike (trivialCofibrations C) f) :
    trivialCofibrations C (colim.map f) := by
  rw [← fibrations_llp]
  intro X Y p hp
  rw [(colimConstAdj (J := WalkingSpan) (C := C)).hasLiftingProperty_iff]
  exact Span.hasLiftingProperty (trivialCofibrations C) (fibrations C) f
    ((Functor.const WalkingSpan).map p) hf (fun _ => hp)

/-- Cofibrations for the direct projective construction on commutative squares. -/
def CofibrationLike (P : MorphismProperty C) [HasPushouts C] :
    MorphismProperty (_root_.CategoryTheory.Square C) :=
  fun _ _ φ => P φ.τ₁ ∧ P (topLatchingMap φ) ∧ P (leftLatchingMap φ) ∧
    P (bottomLatchingMap φ)

/-- A levelwise morphism property on commutative squares. -/
def Level (P : MorphismProperty C) : MorphismProperty (_root_.CategoryTheory.Square C) :=
  fun _ _ φ => P φ.τ₁ ∧ P φ.τ₂ ∧ P φ.τ₃ ∧ P φ.τ₄


/-- Lifting for the classes occurring in the direct projective square construction. -/
lemma hasLiftingProperty [HasPushouts C] (P Q : MorphismProperty C)
    [IsWeakFactorizationSystem P Q]
    {A B X Y : _root_.CategoryTheory.Square C} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : CofibrationLike P i) (hp : Level Q p) : HasLiftingProperty i p := by
  have h₁ : HasLiftingProperty i.τ₁ p.τ₁ := hasLiftingProperty_of_wfs _ _ hi.1 hp.1
  constructor
  intro a b sq
  let sq₁ : CommSq a.τ₁ i.τ₁ p.τ₁ b.τ₁ := ⟨congr_arg (fun k => k.τ₁) sq.w⟩
  let l₁ : B.X₁ ⟶ X.X₁ := sq₁.lift
  let top := Arrow.rightLift P Q ((topArrowFunctor (C := C)).map i)
    ((topArrowFunctor (C := C)).map p) ((topArrowFunctor (C := C)).map a)
    ((topArrowFunctor (C := C)).map b) ((topArrowFunctor (C := C)).map_commSq sq)
    hi.2.1 hp.2.1 l₁ sq₁.fac_left sq₁.fac_right
  let left := Arrow.rightLift P Q ((leftArrowFunctor (C := C)).map i)
    ((leftArrowFunctor (C := C)).map p) ((leftArrowFunctor (C := C)).map a)
    ((leftArrowFunctor (C := C)).map b) ((leftArrowFunctor (C := C)).map_commSq sq)
    hi.2.2.1 hp.2.2.1 l₁ sq₁.fac_left sq₁.fac_right
  have top_fac_left : i.τ₂ ≫ top.right = a.τ₂ := top.fac_left
  have left_fac_left : i.τ₃ ≫ left.right = a.τ₃ := left.fac_left
  let L : bottomObj B ⟶ bottomObj X := pushout.map B.f₁₂ B.f₁₃ X.f₁₂ X.f₁₃
    top.right left.right l₁ top.comm left.comm
  have hLi : bottomMapMap i ≫ L = bottomMapMap a := by
    apply pushout.hom_ext
    · simp [L, bottomMapMap, pushout.map, Category.assoc]
      simp only [← Category.assoc, top_fac_left]
    · simp [L, bottomMapMap, pushout.map, Category.assoc]
      simp only [← Category.assoc, left_fac_left]
  have top_fac_right : top.right ≫ p.τ₂ = b.τ₂ := top.fac_right
  have left_fac_right : left.right ≫ p.τ₃ = b.τ₃ := left.fac_right
  have hLp : L ≫ bottomMapMap p = bottomMapMap b := by
    apply pushout.hom_ext
    · simp [L, bottomMapMap, pushout.map]
      simp only [← Category.assoc, top_fac_right]
    · simp [L, bottomMapMap, pushout.map]
      simp only [← Category.assoc, left_fac_right]
  let bottom := Arrow.rightLift P Q ((bottomArrowFunctor (C := C)).map i)
    ((bottomArrowFunctor (C := C)).map p) ((bottomArrowFunctor (C := C)).map a)
    ((bottomArrowFunctor (C := C)).map b) ((bottomArrowFunctor (C := C)).map_commSq sq)
    hi.2.2.2 hp.2.2.2 L hLi hLp
  have bottom_comm : L ≫ bottomMap X = bottomMap B ≫ bottom.right := bottom.comm
  have hcomm₂₄ : B.f₂₄ ≫ bottom.right = top.right ≫ X.f₂₄ := by
    calc
      B.f₂₄ ≫ bottom.right = pushout.inl B.f₁₂ B.f₁₃ ≫ (bottomMap B ≫ bottom.right) := by
        simp only [reassoc_of% inl_bottomMap]
      _ = pushout.inl B.f₁₂ B.f₁₃ ≫ (L ≫ bottomMap X) := by rw [bottom_comm]
      _ = top.right ≫ X.f₂₄ := by simp [L, bottomMap, pushout.map, Category.assoc]
  have hcomm₃₄ : B.f₃₄ ≫ bottom.right = left.right ≫ X.f₃₄ := by
    calc
      B.f₃₄ ≫ bottom.right = pushout.inr B.f₁₂ B.f₁₃ ≫ (bottomMap B ≫ bottom.right) := by
        simp only [reassoc_of% inr_bottomMap]
      _ = pushout.inr B.f₁₂ B.f₁₃ ≫ (L ≫ bottomMap X) := by rw [bottom_comm]
      _ = left.right ≫ X.f₃₄ := by simp [L, bottomMap, pushout.map, Category.assoc]
  let l : B ⟶ X :=
    { τ₁ := l₁
      τ₂ := top.right
      τ₃ := left.right
      τ₄ := bottom.right
      comm₁₂ := top.comm.symm
      comm₁₃ := left.comm.symm
      comm₂₄ := hcomm₂₄
      comm₃₄ := hcomm₃₄ }
  exact CommSq.HasLift.mk'
    { l := l
      fac_left := by
        apply _root_.CategoryTheory.Square.hom_ext
        · exact sq₁.fac_left
        · exact top.fac_left
        · exact left.fac_left
        · exact bottom.fac_left
      fac_right := by
        apply _root_.CategoryTheory.Square.hom_ext
        · exact sq₁.fac_right
        · exact top.fac_right
        · exact left.fac_right
        · exact bottom.fac_right }


/-- The factorization used by both direct projective square WFSs. -/
noncomputable def factorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] {A B : _root_.CategoryTheory.Square C} (f : A ⟶ B) :
    MapFactorizationData (CofibrationLike P) (Level Q) f := by
  let h₀ := factorizationData P Q f.τ₁
  let top := Arrow.factorizationOfLeft P Q ((topArrowFunctor (C := C)).map f) h₀
  let left := Arrow.factorizationOfLeft P Q ((leftArrowFunctor (C := C)).map f) h₀
  have top_fac_right : top.i.right ≫ top.p.right = f.τ₂ := congr_arg CommaMorphism.right top.fac
  have left_fac_right : left.i.right ≫ left.p.right = f.τ₃ := congr_arg CommaMorphism.right left.fac
  let azi : bottomObj A ⟶ pushout top.Z.hom left.Z.hom :=
    pushout.map A.f₁₂ A.f₁₃ top.Z.hom left.Z.hom top.i.right left.i.right h₀.i top.i.w left.i.w
  let bzz : pushout top.Z.hom left.Z.hom ⟶ bottomObj B :=
    pushout.map top.Z.hom left.Z.hom B.f₁₂ B.f₁₃ top.p.right left.p.right h₀.p top.p.w left.p.w
  have inl_azi : pushout.inl A.f₁₂ A.f₁₃ ≫ azi =
      top.i.right ≫ pushout.inl top.Z.hom left.Z.hom := by simp [azi, pushout.map]
  have inr_azi : pushout.inr A.f₁₂ A.f₁₃ ≫ azi =
      left.i.right ≫ pushout.inr top.Z.hom left.Z.hom := by simp [azi, pushout.map]
  have inl_bzz : pushout.inl top.Z.hom left.Z.hom ≫ bzz =
      top.p.right ≫ pushout.inl B.f₁₂ B.f₁₃ := by
    simp [bzz, pushout.map]
  have inr_bzz : pushout.inr top.Z.hom left.Z.hom ≫ bzz =
      left.p.right ≫ pushout.inr B.f₁₂ B.f₁₃ := by
    simp [bzz, pushout.map]
  let q₄ : pushout azi (bottomMap A) ⟶ B.X₄ :=
    pushout.desc (bzz ≫ bottomMap B) f.τ₄ (by
      apply pushout.hom_ext
      · simp only [reassoc_of% inl_azi, reassoc_of% inl_bzz,
          reassoc_of% inl_bottomMap, reassoc_of% top_fac_right]
        simpa only [inl_bottomMap] using f.comm₂₄.symm
      · simp only [reassoc_of% inr_azi, reassoc_of% inr_bzz,
          reassoc_of% inr_bottomMap, reassoc_of% left_fac_right]
        simpa only [inr_bottomMap] using f.comm₃₄.symm)
  let h₄ := factorizationData P Q q₄
  let Z : _root_.CategoryTheory.Square C :=
    { X₁ := h₀.Z
      X₂ := top.Z.right
      X₃ := left.Z.right
      X₄ := h₄.Z
      f₁₂ := top.Z.hom
      f₁₃ := left.Z.hom
      f₂₄ := pushout.inl top.Z.hom left.Z.hom ≫ pushout.inl azi (bottomMap A) ≫ h₄.i
      f₃₄ := pushout.inr top.Z.hom left.Z.hom ≫ pushout.inl azi (bottomMap A) ≫ h₄.i
      fac := by
        dsimp
        simp only [pushout.condition_assoc] }
  let i : A ⟶ Z :=
    { τ₁ := h₀.i
      τ₂ := top.i.right
      τ₃ := left.i.right
      τ₄ := pushout.inr azi (bottomMap A) ≫ h₄.i
      comm₁₂ := top.i.w.symm
      comm₁₃ := left.i.w.symm
      comm₂₄ := by
        dsimp only [Z]
        calc
          A.f₂₄ ≫ (pushout.inr azi (bottomMap A) ≫ h₄.i) =
              pushout.inl A.f₁₂ A.f₁₃ ≫
                (bottomMap A ≫ (pushout.inr azi (bottomMap A) ≫ h₄.i)) := by
            simp only [reassoc_of% inl_bottomMap]
          _ = pushout.inl A.f₁₂ A.f₁₃ ≫
                (azi ≫ (pushout.inl azi (bottomMap A) ≫ h₄.i)) := by
            simp only [← pushout.condition_assoc]
          _ = top.i.right ≫ (pushout.inl top.Z.hom left.Z.hom ≫
                (pushout.inl azi (bottomMap A) ≫ h₄.i)) := by
            simp only [reassoc_of% inl_azi]
      comm₃₄ := by
        dsimp only [Z]
        calc
          A.f₃₄ ≫ (pushout.inr azi (bottomMap A) ≫ h₄.i) =
              pushout.inr A.f₁₂ A.f₁₃ ≫
                (bottomMap A ≫ (pushout.inr azi (bottomMap A) ≫ h₄.i)) := by
            simp only [reassoc_of% inr_bottomMap]
          _ = pushout.inr A.f₁₂ A.f₁₃ ≫
                (azi ≫ (pushout.inl azi (bottomMap A) ≫ h₄.i)) := by
            simp only [← pushout.condition_assoc]
          _ = left.i.right ≫ (pushout.inr top.Z.hom left.Z.hom ≫
                (pushout.inl azi (bottomMap A) ≫ h₄.i)) := by
            simp only [reassoc_of% inr_azi] }
  let p : Z ⟶ B :=
    { τ₁ := h₀.p
      τ₂ := top.p.right
      τ₃ := left.p.right
      τ₄ := h₄.p
      comm₁₂ := top.p.w.symm
      comm₁₃ := left.p.w.symm
      comm₂₄ := by
        dsimp only [Z]
        simp only [q₄, Category.assoc, h₄.fac, pushout.inl_desc, reassoc_of% inl_bzz]
      comm₃₄ := by
        dsimp only [Z]
        simp only [q₄, Category.assoc, h₄.fac, pushout.inl_desc, reassoc_of% inr_bzz]
        simp only [inr_bottomMap] }
  have hbottomZ : bottomMap Z = pushout.inl azi (bottomMap A) ≫ h₄.i := by
    apply pushout.hom_ext
    · simp only [bottomMap, Z, pushout.inl_desc]
    · simp only [bottomMap, Z, pushout.inr_desc]
  have hlatch : bottomLatchingMap i = h₄.i := by
    apply pushout.hom_ext
    · rw [Arrow.inl_latchingMap]
      -- Expose the two components of the bottom arrow functor.
      change bottomMap Z = pushout.inl (bottomMapMap i) (bottomMap A) ≫ h₄.i
      exact hbottomZ
    · rw [Arrow.inr_latchingMap]
      -- Expose the fourth component of `i` and the bottom arrow functor.
      change i.τ₄ = pushout.inr (bottomMapMap i) (bottomMap A) ≫ h₄.i
      dsimp only [i]
  refine
    { Z := Z
      i := i
      p := p
      fac := ?_
      hi := ?_
      hp := ?_ }
  · apply _root_.CategoryTheory.Square.hom_ext
    · exact h₀.fac
    · exact top_fac_right
    · exact left_fac_right
    · -- Expose the fourth component of the composite.
      change (pushout.inr azi (bottomMap A) ≫ h₄.i) ≫ h₄.p = f.τ₄
      rw [Category.assoc, h₄.fac]
      simp [q₄]
  · exact ⟨h₀.hi, top.hi.2, left.hi.2, by rw [hlatch]; exact h₄.hi⟩
  · exact ⟨h₀.hp, top.hp.2, left.hp.2, h₄.hp⟩

/-- Factorization for the classes occurring in the direct projective square construction. -/
noncomputable instance hasFactorization [HasPushouts C] (P Q : MorphismProperty C)
    [HasFactorization P Q] : HasFactorization (CofibrationLike P) (Level Q) where
  nonempty_mapFactorizationData f := ⟨factorization P Q f⟩


instance level_isStableUnderRetracts (P : MorphismProperty C)
    [P.IsStableUnderRetracts] : (Level P).IsStableUnderRetracts where
  of_retract h hf :=
    ⟨P.of_retract (h.map _root_.CategoryTheory.Square.evaluation₁) hf.1,
      P.of_retract (h.map _root_.CategoryTheory.Square.evaluation₂) hf.2.1,
      P.of_retract (h.map _root_.CategoryTheory.Square.evaluation₃) hf.2.2.1,
      P.of_retract (h.map _root_.CategoryTheory.Square.evaluation₄) hf.2.2.2⟩

instance level_hasTwoOutOfThreeProperty (P : MorphismProperty C)
    [P.HasTwoOutOfThreeProperty] : (Level P).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := ⟨P.comp_mem _ _ hf.1 hg.1, P.comp_mem _ _ hf.2.1 hg.2.1,
    P.comp_mem _ _ hf.2.2.1 hg.2.2.1, P.comp_mem _ _ hf.2.2.2 hg.2.2.2⟩
  of_postcomp _ _ hg hfg := ⟨P.of_postcomp _ _ hg.1 hfg.1,
    P.of_postcomp _ _ hg.2.1 hfg.2.1, P.of_postcomp _ _ hg.2.2.1 hfg.2.2.1,
    P.of_postcomp _ _ hg.2.2.2 hfg.2.2.2⟩
  of_precomp _ _ hf hfg := ⟨P.of_precomp _ _ hf.1 hfg.1,
    P.of_precomp _ _ hf.2.1 hfg.2.1, P.of_precomp _ _ hf.2.2.1 hfg.2.2.1,
    P.of_precomp _ _ hf.2.2.2 hfg.2.2.2⟩

/-- Retract stability of the four projective square latching conditions. -/
noncomputable instance cofibrationLike_isStableUnderRetracts [HasPushouts C]
    (P : MorphismProperty C) [P.IsStableUnderRetracts] :
    (CofibrationLike P).IsStableUnderRetracts where
  of_retract h hg :=
    ⟨P.of_retract (h.map _root_.CategoryTheory.Square.evaluation₁) hg.1,
      P.of_retract (Retract.map h
        ((topArrowFunctor (C := C)).mapArrow ⋙ Arrow.latchingFunctor)) hg.2.1,
      P.of_retract (Retract.map h
        ((leftArrowFunctor (C := C)).mapArrow ⋙ Arrow.latchingFunctor)) hg.2.2.1,
      P.of_retract (Retract.map h
        ((bottomArrowFunctor (C := C)).mapArrow ⋙ Arrow.latchingFunctor)) hg.2.2.2⟩

/-- The weak factorization system underlying the direct projective construction on squares. -/
noncomputable instance isWeakFactorizationSystem [HasPushouts C]
    (P Q : MorphismProperty C) [IsWeakFactorizationSystem P Q] :
    IsWeakFactorizationSystem (CofibrationLike P) (Level Q) := by
  let _ : P.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs P Q]
    infer_instance
  let _ : Q.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs P Q]
    infer_instance
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp => hasLiftingProperty P Q i p hi hp)

/-- The three-vertex part of a square cofibration is a span cofibration. -/
lemma cofibrationLike_topLeftSpan [HasPushouts C] (P : MorphismProperty C)
    {A B : _root_.CategoryTheory.Square C} (i : A ⟶ B) (hi : CofibrationLike P i) :
    Span.CofibrationLike P ((topLeftSpan (C := C)).map i) := by
  -- Expose the central-component-and-latching definition from the span module.
  change P i.τ₁ ∧ ∀ j, P (Span.latchingMap j ((topLeftSpan (C := C)).map i))
  refine ⟨hi.1, fun j => ?_⟩
  cases j
  · exact hi.2.1
  · exact hi.2.2.1

/-- The first three components of a levelwise property on squares. -/
lemma level_topLeftSpan (P : MorphismProperty C)
    {A B : _root_.CategoryTheory.Square C} (i : A ⟶ B) (hi : Level P i) :
    P.functorCategory WalkingSpan ((topLeftSpan (C := C)).map i) := by
  rintro (_ | _ | _)
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2.1

/-- The bottom latching-object map of a square trivial cofibration is a trivial cofibration. -/
lemma trivialCofibration_bottomMapMap_of_trivial [ModelCategory C]
    {A B : _root_.CategoryTheory.Square C} (i : A ⟶ B)
    (hi : CofibrationLike (trivialCofibrations C) i) :
    trivialCofibrations C (bottomMapMap i) := by
  rw [bottomMapMap_eq_colim_map]
  exact trivialCofibration_colim _ (cofibrationLike_topLeftSpan _ i hi)

/-- The bottom latching-object map of a weakly equivalent square cofibration. -/
lemma trivialCofibration_bottomMapMap [ModelCategory C]
    {A B : _root_.CategoryTheory.Square C} (i : A ⟶ B)
    (hi : CofibrationLike (cofibrations C) i) (hwi : Level (weakEquivalences C) i) :
    trivialCofibrations C (bottomMapMap i) := by
  rw [bottomMapMap_eq_colim_map]
  apply trivialCofibration_colim
  exact (Span.cofibrationLike_trivialCofibrations _).2
    ⟨cofibrationLike_topLeftSpan _ i hi, level_topLeftSpan _ i hwi⟩

/-- The four-latching-condition formulation of a projective trivial cofibration of squares. -/
lemma cofibrationLike_trivialCofibrations [ModelCategory C]
    {A B : _root_.CategoryTheory.Square C} (i : A ⟶ B) :
    CofibrationLike (trivialCofibrations C) i ↔
      CofibrationLike (cofibrations C) i ∧ Level (weakEquivalences C) i := by
  constructor
  · intro hi
    have ht := (Arrow.cofibrationLike_trivialCofibrations
      ((topArrowFunctor (C := C)).map i)).1 ⟨hi.1, hi.2.1⟩
    have hl := (Arrow.cofibrationLike_trivialCofibrations
      ((leftArrowFunctor (C := C)).map i)).1 ⟨hi.1, hi.2.2.1⟩
    have hb := (Arrow.cofibrationLike_trivialCofibrations
      ((bottomArrowFunctor (C := C)).map i)).1
      ⟨trivialCofibration_bottomMapMap_of_trivial i hi, hi.2.2.2⟩
    exact ⟨⟨ht.1.1, ht.1.2, hl.1.2, hb.1.2⟩, ht.2.1, ht.2.2, hl.2.2, hb.2.2⟩
  · rintro ⟨hi, hwi⟩
    have hbt := trivialCofibration_bottomMapMap i hi hwi
    have ht := (Arrow.cofibrationLike_trivialCofibrations
      ((topArrowFunctor (C := C)).map i)).2
      ⟨⟨hi.1, hi.2.1⟩, hwi.1, hwi.2.1⟩
    have hl := (Arrow.cofibrationLike_trivialCofibrations
      ((leftArrowFunctor (C := C)).map i)).2
      ⟨⟨hi.1, hi.2.2.1⟩, hwi.1, hwi.2.2.1⟩
    have hb := (Arrow.cofibrationLike_trivialCofibrations
      ((bottomArrowFunctor (C := C)).map i)).2
      ⟨⟨hbt.1, hi.2.2.2⟩, hbt.2, hwi.2.2.2⟩
    exact ⟨ht.1, ht.2, hl.2, hb.2⟩

lemma level_inf (P Q : MorphismProperty C) {A B : _root_.CategoryTheory.Square C}
    (f : A ⟶ B) : Level (P ⊓ Q) f ↔ (Level P ⊓ Level Q) f := by
  constructor
  · rintro ⟨⟨hP₁, hQ₁⟩, ⟨hP₂, hQ₂⟩, ⟨hP₃, hQ₃⟩, hP₄, hQ₄⟩
    exact ⟨⟨hP₁, hP₂, hP₃, hP₄⟩, hQ₁, hQ₂, hQ₃, hQ₄⟩
  · rintro ⟨⟨hP₁, hP₂, hP₃, hP₄⟩, hQ₁, hQ₂, hQ₃, hQ₄⟩
    exact ⟨⟨hP₁, hQ₁⟩, ⟨hP₂, hQ₂⟩, ⟨hP₃, hQ₃⟩, hP₄, hQ₄⟩

/-- Levelwise fibrations for the direct projective model structure on squares. -/
@[instance_reducible] def categoryWithFibrations [ModelCategory C] :
    CategoryWithFibrations (_root_.CategoryTheory.Square C) where
  fibrations := Level (fibrations C)

/-- Latching cofibrations for the direct projective model structure on squares. -/
@[instance_reducible] def categoryWithCofibrations [ModelCategory C] :
    CategoryWithCofibrations (_root_.CategoryTheory.Square C) where
  cofibrations := CofibrationLike (cofibrations C)

/-- Levelwise weak equivalences for the direct projective model structure on squares. -/
@[instance_reducible] def categoryWithWeakEquivalences [ModelCategory C] :
    CategoryWithWeakEquivalences (_root_.CategoryTheory.Square C) where
  weakEquivalences := Level (weakEquivalences C)

/-- The direct projective model structure on commutative squares in a model category. -/
@[instance_reducible] noncomputable def modelCategory [ModelCategory C] :
    ModelCategory (_root_.CategoryTheory.Square C) := by
  let hfib : CategoryWithFibrations (_root_.CategoryTheory.Square C) :=
    categoryWithFibrations (C := C)
  let hcof : CategoryWithCofibrations (_root_.CategoryTheory.Square C) :=
    categoryWithCofibrations (C := C)
  let hwe : CategoryWithWeakEquivalences (_root_.CategoryTheory.Square C) :=
    categoryWithWeakEquivalences (C := C)
  let e := _root_.CategoryTheory.Square.arrowArrowEquivalence (C := C)
  exact @HomotopicalAlgebra.ModelCategory.mk' (_root_.CategoryTheory.Square C) _
    hfib hcof hwe
    (by exact ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩)
    (by exact ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩)
    (by
      change (Level (weakEquivalences C)).HasTwoOutOfThreeProperty
      infer_instance)
    (by
      let heq : @trivialFibrations (_root_.CategoryTheory.Square C) _ hfib hwe =
          Level (trivialFibrations C) := by
        ext A B p
        exact (level_inf (fibrations C) (weakEquivalences C) p).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (cofibrations C)) (Level (trivialFibrations C))))
    (by
      let heq : @trivialCofibrations (_root_.CategoryTheory.Square C) _ hcof hwe =
          CofibrationLike (trivialCofibrations C) := by
        ext A B i
        exact (cofibrationLike_trivialCofibrations i).symm
      rw [heq]
      exact inferInstanceAs (IsWeakFactorizationSystem
        (CofibrationLike (trivialCofibrations C)) (Level (fibrations C))))


noncomputable section

section LevelwiseCharacterizations

variable [ModelCategory C]

local instance : ModelCategory (_root_.CategoryTheory.Square C) := modelCategory

/-- Fibrations in the direct projective square structure are levelwise. -/
theorem fibration_iff {A B : _root_.CategoryTheory.Square C} (f : A ⟶ B) :
    Fibration f ↔ Fibration f.τ₁ ∧ Fibration f.τ₂ ∧ Fibration f.τ₃ ∧ Fibration f.τ₄ := by
  simp only [_root_.HomotopicalAlgebra.fibration_iff]
  rfl

/-- Weak equivalences in the direct projective square structure are levelwise. -/
theorem weakEquivalence_iff {A B : _root_.CategoryTheory.Square C} (f : A ⟶ B) :
    WeakEquivalence f ↔
      WeakEquivalence f.τ₁ ∧ WeakEquivalence f.τ₂ ∧
      WeakEquivalence f.τ₃ ∧ WeakEquivalence f.τ₄ := by
  simp only [_root_.HomotopicalAlgebra.weakEquivalence_iff]
  rfl

end LevelwiseCharacterizations

end

end HomotopicalAlgebra.Projective.Square
