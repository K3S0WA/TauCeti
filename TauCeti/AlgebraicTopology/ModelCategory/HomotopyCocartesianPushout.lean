/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare
public import TauCeti.AlgebraicTopology.ModelCategory.Localization
public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Span

/-!
# Homotopy-cocartesian pushout squares

This file proves ModelCategories §3.2.3. Cofibrant pushout squares are homotopy
cocartesian, and every homotopy-cocartesian square is isomorphic in the localized category
of commutative squares to a cofibrant pushout square. The actual transpose of a square gives
an equivalent condition, via its induced endofunctor on the localized category of squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ vDS uDS

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
  {DS : Type uDS} [Category.{vDS} DS]

/-- The natural transformation on nonterminal spans induced by a morphism of squares. -/
def spanMap {S T : CommutativeSquare C} (φ : S ⟶ T) : span S ⟶ span T :=
  spanHomMk φ.left.left φ.right.left φ.left.right
    (congrArg (fun k ↦ k.left) φ.w).symm φ.left.w.symm

/-- The transpose endofunctor, which exchanges the two middle corners of a square. -/
def transposeFunctor : CommutativeSquare C ⥤ CommutativeSquare C :=
  Square.fromArrowArrowFunctor' ⋙ Square.flipFunctor ⋙ Square.toArrowArrowFunctor'

/-- The actual transpose of a commutative square, not its opposite. -/
def transpose (S : CommutativeSquare C) : CommutativeSquare C := transposeFunctor.obj S

@[simp]
lemma transpose_transpose (S : CommutativeSquare C) : transpose (transpose S) = S := by
  cases S
  rfl

/-- The pushout square whose fourth corner is the ordinary colimit of a given span. -/
noncomputable def pushoutSquare (F : WalkingSpan ⥤ C) [HasColimit F] :
    CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := F.obj WalkingSpan.zero
      X₂ := F.obj WalkingSpan.right
      X₃ := F.obj WalkingSpan.left
      X₄ := colimit F
      f₁₂ := F.map WalkingSpan.Hom.snd
      f₁₃ := F.map WalkingSpan.Hom.fst
      f₂₄ := colimit.ι F WalkingSpan.right
      f₃₄ := colimit.ι F WalkingSpan.left
      fac := (colimit.w F WalkingSpan.Hom.snd).trans
        (colimit.w F WalkingSpan.Hom.fst).symm }

/-- The cocone of the pushout square of a span is its ordinary colimit cocone. -/
noncomputable def pushoutSquareIsColimit (F : WalkingSpan ⥤ C) [HasColimit F] :
    IsColimit (cocone (pushoutSquare F)) := by
  exact IsColimit.equivOfNatIsoOfIso (diagramIsoSpan F) (colimit.cocone F)
    (cocone (pushoutSquare F)) (PushoutCocone.isoMk (colimit.cocone F))
    (colimit.isColimit F)

variable [ModelCategory C]

/-- Homotopy-cocartesianness is invariant under a weak equivalence of commutative squares. -/
lemma isHomotopyCocartesian_iff_of_weakEquivalence
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ T := by
  let τ := spanMap φ
  have hφ' := (Projective.weakEquivalence_square_iff φ).1 hφ
  have hτ : ∀ j, (weakEquivalences C) (τ.app j) := by
    intro j
    change (weakEquivalences C) ((spanMap φ).app j)
    rcases j with (_ | _ | _)
    · change (weakEquivalences C) φ.left.left
      exact (weakEquivalence_iff _).1 hφ'.1.1
    · change (weakEquivalences C) φ.right.left
      exact (weakEquivalence_iff _).1 hφ'.2.1
    · change (weakEquivalences C) φ.left.right
      exact (weakEquivalence_iff _).1 hφ'.1.2
  have hleft : φ.left.left ≫ T.hom.left = S.hom.left ≫ φ.right.left := by
    simpa only [Arrow.comp_left] using congrArg (fun k ↦ k.left) φ.w
  have hc : (Cocone.precompose τ).obj (cocone T) =
      (cocone S).extend φ.right.right := by
    change ({ pt := _, ι := _ } : Cocone (span S)) = { pt := _, ι := _ }
    rw [Cocone.mk.injEq]
    refine ⟨rfl, heq_of_eq ?_⟩
    ext (_ | _ | _)
    · change φ.left.left ≫ (T.hom.left ≫ T.right.hom) =
        (S.hom.left ≫ S.right.hom) ≫ φ.right.right
      calc
        _ = (φ.left.left ≫ T.hom.left) ≫ T.right.hom := (Category.assoc ..).symm
        _ = (S.hom.left ≫ φ.right.left) ≫ T.right.hom := by
          rw [hleft]
        _ = S.hom.left ≫ (φ.right.left ≫ T.right.hom) := Category.assoc ..
        _ = S.hom.left ≫ (S.right.hom ≫ φ.right.right) := by rw [φ.right.w]
        _ = _ := (Category.assoc ..).symm
    · exact φ.right.w
    · exact congrArg (fun k ↦ k.right) φ.w
  calc
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
        IsHomotopyColimitCocone (weakEquivalences C) L LJ
          ((cocone S).extend φ.right.right) :=
      (isHomotopyColimitCocone_extend_iff (weakEquivalences C) L LJ
        (cocone S) φ.right.right ((weakEquivalence_iff _).1 hφ'.2.2)).symm
    _ ↔ IsHomotopyColimitCocone (weakEquivalences C) L LJ
          ((Cocone.precompose τ).obj (cocone T)) := by rw [hc]
    _ ↔ IsHomotopyCocartesian (weakEquivalences C) L LJ T :=
      isHomotopyColimitCocone_precompose_iff (weakEquivalences C) L LJ τ hτ (cocone T)

/-- A pushout square with cofibrations between cofibrant objects on all four sides. -/
structure IsCofibrantPushout (S : CommutativeSquare C) : Prop where
  isPushout : CategoryTheory.IsPushout S.hom.left S.left.hom S.right.hom S.hom.right
  cofibrant_initial : IsCofibrant S.left.left
  cofibrant_left : IsCofibrant S.right.left
  cofibrant_right : IsCofibrant S.left.right
  cofibrant_terminal : IsCofibrant S.right.right
  cofibration_top : Cofibration S.left.hom
  cofibration_left : Cofibration S.hom.left
  cofibration_bottom : Cofibration S.right.hom
  cofibration_right : Cofibration S.hom.right

/-- The colimit-constant adjunction for spans is Quillen for the projective structure. -/
private lemma isQuillen_colimConstAdj_span [HasColimitsOfShape WalkingSpan C] :
    (colimConstAdj (J := WalkingSpan) (C := C)).IsQuillen := by
  let _ : IsRightQuillen (Functor.const WalkingSpan : C ⥤ (WalkingSpan ⥤ C)) := by
    apply IsRightQuillen.of
    · intro X Y f hf
      change fibrations (WalkingSpan ⥤ C) _
      rw [Projective.fibrations_span_def]
      exact fun _ ↦ hf
    · intro X Y f hf
      change trivialFibrations (WalkingSpan ⥤ C) _
      rw [Projective.trivialFibrations_span_eq]
      exact fun _ ↦ hf
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

private theorem isHomotopyColimitCocone_of_isColimit
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    [HasColimitsOfShape WalkingSpan C]
    {F : WalkingSpan ⥤ C} (hF : IsCofibrant F) (c : Cocone F) (hc : IsColimit c) :
    IsHomotopyColimitCocone (weakEquivalences C) L LJ c := by
  let _ := isQuillen_colimConstAdj_span (C := C)
  apply (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
    L LJ Projective.weakEquivalences_span_def (𝟙 F) inferInstance hF c).2
  have hq : colimit.desc F ((Cocone.precompose (𝟙 F)).obj c) =
      ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom := by
    apply colimit.hom_ext
    intro j
    simp
  rw [hq, weakEquivalence_iff]
  exact (weakEquivalences C).of_isIso _

/-- **ModelCategories §3.2.3, Example 2.3.23.** A cofibrant pushout square is homotopy
cocartesian. -/
theorem isHomotopyCocartesian_of_isCofibrantPushout
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (S : CommutativeSquare C) (hS : IsCofibrantPushout S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S := by
  apply isHomotopyColimitCocone_of_isColimit L LJ ?_ (cocone S)
    hS.isPushout.isColimit
  rw [Projective.isCofibrant_span_iff]
  exact ⟨⟨hS.cofibrant_initial, hS.cofibrant_left, hS.cofibrant_right⟩,
    hS.cofibration_left, hS.cofibration_top⟩

/-- The ordinary pushout square of a cofibrant span is cofibrant in the sense of §3.2.3. -/
lemma isCofibrantPushout_pushoutSquare (F : WalkingSpan ⥤ C) [HasColimit F]
    (hF : IsCofibrant F) : IsCofibrantPushout (pushoutSquare F) := by
  rw [Projective.isCofibrant_span_iff] at hF
  let hp : CategoryTheory.IsPushout (F.map WalkingSpan.Hom.fst)
      (F.map WalkingSpan.Hom.snd) (colimit.ι F WalkingSpan.left)
      (colimit.ι F WalkingSpan.right) :=
    CategoryTheory.IsPushout.of_isColimit_cocone (colimit.isColimit F)
  have hb : Cofibration (colimit.ι F WalkingSpan.left) := (cofibration_iff _).2
    ((cofibrations C).of_isPushout hp ((cofibration_iff _).1 hF.2.2))
  have hr : Cofibration (colimit.ι F WalkingSpan.right) := (cofibration_iff _).2
    ((cofibrations C).of_isPushout hp.flip ((cofibration_iff _).1 hF.2.1))
  exact
    { isPushout := hp
      cofibrant_initial := hF.1.1
      cofibrant_left := hF.1.2.1
      cofibrant_right := hF.1.2.2
      cofibrant_terminal :=
        @isCofibrant_of_cofibration C _ _ _ _ _ _ (colimit.ι F WalkingSpan.right)
          hr hF.1.2.2
      cofibration_top := hF.2.2
      cofibration_left := hF.2.1
      cofibration_bottom := hb
      cofibration_right := hr }

/-- The comparison from the ordinary pushout of a span resolution to the original square. -/
noncomputable def pushoutSquareMap {S : CommutativeSquare C} {F : WalkingSpan ⥤ C}
    [HasColimit F] (τ : F ⟶ span S) : pushoutSquare F ⟶ S := by
  let φ : Square.fromArrowArrowFunctor'.obj (pushoutSquare F) ⟶
      Square.fromArrowArrowFunctor'.obj S :=
    { τ₁ := τ.app WalkingSpan.zero
      τ₂ := τ.app WalkingSpan.right
      τ₃ := τ.app WalkingSpan.left
      τ₄ := colimit.desc F ((Cocone.precompose τ).obj (cocone S))
      comm₁₂ := by
        change F.map WalkingSpan.Hom.snd ≫ τ.app WalkingSpan.right =
          τ.app WalkingSpan.zero ≫ S.left.hom
        exact τ.naturality WalkingSpan.Hom.snd
      comm₁₃ := by
        change F.map WalkingSpan.Hom.fst ≫ τ.app WalkingSpan.left =
          τ.app WalkingSpan.zero ≫ S.hom.left
        exact τ.naturality WalkingSpan.Hom.fst
      comm₂₄ := by
        change colimit.ι F WalkingSpan.right ≫ colimit.desc F
          ((Cocone.precompose τ).obj (cocone S)) = τ.app WalkingSpan.right ≫ S.hom.right
        rw [colimit.ι_desc]
        rfl
      comm₃₄ := by
        change colimit.ι F WalkingSpan.left ≫ colimit.desc F
          ((Cocone.precompose τ).obj (cocone S)) = τ.app WalkingSpan.left ≫ S.right.hom
        rw [colimit.ι_desc]
        rfl }
  exact Square.toArrowArrowFunctor'.map φ

/-- If a square is homotopy cocartesian, every cofibrant weak-equivalence resolution of its
span gives a weak equivalence from the associated ordinary pushout square. -/
lemma weakEquivalence_pushoutSquareMap [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    {S : CommutativeSquare C} {F : WalkingSpan ⥤ C} (τ : F ⟶ span S)
    (hτ : WeakEquivalence τ) (hF : IsCofibrant F)
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    WeakEquivalence (pushoutSquareMap τ) := by
  let _ := isQuillen_colimConstAdj_span (C := C)
  have hτ' := (Projective.weakEquivalence_span_iff τ).1 hτ
  have hd : WeakEquivalence (colimit.desc F ((Cocone.precompose τ).obj (cocone S))) :=
    (Quillen.isHomotopyColimitCocone_iff_weakEquivalence_colimit_desc_precompose
      L LJ Projective.weakEquivalences_span_def τ hτ hF (cocone S)).1 hS
  rw [Projective.weakEquivalence_square_iff]
  exact ⟨⟨hτ' WalkingSpan.zero, hτ' WalkingSpan.right⟩,
    hτ' WalkingSpan.left, hd⟩

private lemma iff_of_weakInvariant_of_localized_iso {P : C → Prop}
    (hP : ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence f → (P X ↔ P Y))
    (LS : C ⥤ DS) [LS.IsLocalization (weakEquivalences C)] {X Y : C}
    (e : LS.obj X ≅ LS.obj Y) : P X ↔ P Y := by
  let QX := CofibrantObject.HoCat.resolutionObj X
  let QY := CofibrantObject.HoCat.resolutionObj Y
  let RX := FibrantObject.HoCat.resolutionObj QX
  let RY := FibrantObject.HoCat.resolutionObj QY
  let pX := CofibrantObject.HoCat.pResolutionObj X
  let pY := CofibrantObject.HoCat.pResolutionObj Y
  let iX := FibrantObject.HoCat.iResolutionObj QX
  let iY := FibrantObject.HoCat.iResolutionObj QY
  have hpX : WeakEquivalence pX := inferInstance
  have hpY : WeakEquivalence pY := inferInstance
  have hiX : WeakEquivalence iX := inferInstance
  have hiY : WeakEquivalence iY := inferInstance
  let _ : IsIso (LS.map pX) := Localization.inverts LS _ _ ((weakEquivalence_iff _).1 hpX)
  let _ : IsIso (LS.map pY) := Localization.inverts LS _ _ ((weakEquivalence_iff _).1 hpY)
  let _ : IsIso (LS.map iX) := Localization.inverts LS _ _ ((weakEquivalence_iff _).1 hiX)
  let _ : IsIso (LS.map iY) := Localization.inverts LS _ _ ((weakEquivalence_iff _).1 hiY)
  let f₀ : LS.obj RX ⟶ LS.obj RY :=
    inv (LS.map iX) ≫ LS.map pX ≫ e.hom ≫ inv (LS.map pY) ≫ LS.map iY
  let _ : IsIso f₀ := by dsimp only [f₀]; infer_instance
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization LS RX RY f₀
  have hf' : WeakEquivalence f := (weakEquivalence_iff_isIso_map LS f).2 (by
    rw [hf]
    infer_instance)
  calc
    P X ↔ P QX := (hP pX hpX).symm
    _ ↔ P RX := hP iX hiX
    _ ↔ P RY := hP f hf'
    _ ↔ P QY := (hP iY hiY).symm
    _ ↔ P Y := hP pY hpY

/-- Homotopy-cocartesianness is invariant under a genuine isomorphism in any localized
category of commutative squares. -/
lemma isHomotopyCocartesian_iff_of_localized_iso
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    {S T : CommutativeSquare C} (e : LS.obj S ≅ LS.obj T) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ T :=
  iff_of_weakInvariant_of_localized_iso
    (fun φ hφ ↦ isHomotopyCocartesian_iff_of_weakEquivalence L LJ φ hφ) LS e

/-- **ModelCategories §3.2.3, Remark 2.3.24.** A square is homotopy cocartesian exactly when
it is isomorphic in the localized category of commutative squares to a cofibrant pushout square. -/
theorem isHomotopyCocartesian_iff_exists_isCofibrantPushout_iso
    [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    (S : CommutativeSquare C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      ∃ P : CommutativeSquare C, IsCofibrantPushout P ∧
        Nonempty (LS.obj S ≅ LS.obj P) := by
  constructor
  · intro hS
    let F := CofibrantObject.HoCat.resolutionObj (span S)
    let τ := CofibrantObject.HoCat.pResolutionObj (span S)
    have hF : IsCofibrant F := inferInstance
    have hτ : WeakEquivalence τ := inferInstance
    have hφ := weakEquivalence_pushoutSquareMap L LJ τ hτ hF hS
    refine ⟨pushoutSquare F, isCofibrantPushout_pushoutSquare F hF, ⟨?_⟩⟩
    exact (Localization.isoOfHom LS (weakEquivalences _) (pushoutSquareMap τ)
      ((weakEquivalence_iff _).1 hφ)).symm
  · rintro ⟨P, hP, ⟨e⟩⟩
    exact (isHomotopyCocartesian_iff_of_localized_iso L LJ LS e).2
      (isHomotopyCocartesian_of_isCofibrantPushout L LJ P hP)

/-- Transpose preserves levelwise weak equivalences of squares. -/
lemma weakEquivalence_transpose {S T : CommutativeSquare C} (φ : S ⟶ T)
    (hφ : WeakEquivalence φ) : WeakEquivalence (transposeFunctor.map φ) := by
  rw [Projective.weakEquivalence_square_iff] at hφ ⊢
  exact ⟨⟨hφ.1.1, hφ.2.1⟩, hφ.1.2, hφ.2.2⟩

/-- Transpose preserves cofibrant pushout squares. -/
lemma IsCofibrantPushout.transpose {S : CommutativeSquare C}
    (hS : IsCofibrantPushout S) : IsCofibrantPushout (transpose S) :=
  { isPushout := hS.isPushout.flip
    cofibrant_initial := hS.cofibrant_initial
    cofibrant_left := hS.cofibrant_right
    cofibrant_right := hS.cofibrant_left
    cofibrant_terminal := hS.cofibrant_terminal
    cofibration_top := hS.cofibration_left
    cofibration_left := hS.cofibration_top
    cofibration_bottom := hS.cofibration_right
    cofibration_right := hS.cofibration_bottom }

theorem isInvertedBy_transpose (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences _)] :
    (weakEquivalences (CommutativeSquare C)).IsInvertedBy (transposeFunctor ⋙ LS) := by
  intro X Y φ hφ
  apply Localization.inverts LS (weakEquivalences _) (transposeFunctor.map φ)
  exact (weakEquivalence_iff _).1 (weakEquivalence_transpose φ ((weakEquivalence_iff _).2 hφ))

/-- The endofunctor induced by actual transpose on a localized category of squares. -/
def localizedTranspose (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences _)] : DS ⥤ DS :=
  Localization.lift (transposeFunctor ⋙ LS) (isInvertedBy_transpose LS) LS

/-- The compatibility of localized transpose with the localization functor. -/
def localizedTransposeFac (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences _)] :
    LS ⋙ localizedTranspose LS ≅ transposeFunctor ⋙ LS :=
  Localization.fac (transposeFunctor ⋙ LS) (isInvertedBy_transpose LS) LS

/-- Localized transpose sends a genuine localized-square isomorphism to another one. -/
def localizedTransposeIso (LS : CommutativeSquare C ⥤ DS)
    [LS.IsLocalization (weakEquivalences _)] {S T : CommutativeSquare C}
    (e : LS.obj S ≅ LS.obj T) : LS.obj (transpose S) ≅ LS.obj (transpose T) :=
  ((localizedTransposeFac LS).app S).symm ≪≫
    (localizedTranspose LS).mapIso e ≪≫ (localizedTransposeFac LS).app T

private lemma isHomotopyCocartesian_transpose_of [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    (S : CommutativeSquare C)
    (hS : IsHomotopyCocartesian (weakEquivalences C) L LJ S) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose S) := by
  obtain ⟨P, hP, ⟨e⟩⟩ :=
    (isHomotopyCocartesian_iff_exists_isCofibrantPushout_iso L LJ LS S).1 hS
  exact (isHomotopyCocartesian_iff_exists_isCofibrantPushout_iso L LJ LS (transpose S)).2
    ⟨transpose P, hP.transpose, ⟨localizedTransposeIso LS e⟩⟩

/-- **ModelCategories §3.2.3, Proposition 2.3.25.** A square is homotopy cocartesian exactly
when its actual transpose is. -/
theorem isHomotopyCocartesian_transpose_iff [HasColimitsOfShape WalkingSpan C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpan)]
    (LS : CommutativeSquare C ⥤ DS) [LS.IsLocalization (weakEquivalences _)]
    (S : CommutativeSquare C) :
    IsHomotopyCocartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCocartesian (weakEquivalences C) L LJ (transpose S) := by
  constructor
  · exact isHomotopyCocartesian_transpose_of L LJ LS S
  · intro h
    have h' := isHomotopyCocartesian_transpose_of L LJ LS (transpose S) h
    simpa only [transpose_transpose] using h'

end HomotopicalAlgebra.Projective.CommutativeSquare
