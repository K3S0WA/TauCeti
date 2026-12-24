/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedLimits
public import TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPasting
public import TauCeti.AlgebraicTopology.ModelCategory.Injective.Cospan
public import TauCeti.CategoryTheory.Localization.HomotopyLimitInvariance

import all TauCeti.AlgebraicTopology.ModelCategory.HomotopySquare

/-!
# Homotopy-cartesian pullback squares

The actual cone of a commutative square is identified with its pullback cone. A pullback square
whose four objects are fibrant and whose four sides are fibrations is therefore homotopy
cartesian, by the direct derived-limit criterion for a fibrant cospan.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Localization

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective.CommutativeSquare

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The cospan formed by the three noninitial corners of a commutative square. -/
abbrev cospan (S : CommutativeSquare C) : WalkingSpanᵒᵖ ⥤ C :=
  (span (op S)).leftOp

lemma cospan_obj_zero (S : CommutativeSquare C) :
    (cospan S).obj (Opposite.op WalkingSpan.zero) = S.right.right := by
  cases S
  rfl

lemma cospan_obj_left (S : CommutativeSquare C) :
    (cospan S).obj (Opposite.op WalkingSpan.left) = S.right.left := by
  cases S
  rfl

lemma cospan_obj_right (S : CommutativeSquare C) :
    (cospan S).obj (Opposite.op WalkingSpan.right) = S.left.right := by
  cases S
  rfl

lemma cospan_map_op_fst (S : CommutativeSquare C) :
    (cospan S).map (Quiver.Hom.op WalkingSpan.Hom.fst) = S.right.hom := by
  cases S
  rfl

lemma cospan_map_op_snd (S : CommutativeSquare C) :
    (cospan S).map (Quiver.Hom.op WalkingSpan.Hom.snd) = S.hom.right := by
  cases S
  rfl

/-- The actual cone of a commutative square on its noninitial cospan. -/
abbrev pullbackCone (S : CommutativeSquare C) : Cone (cospan S) :=
  spanCone S

/-- The cone point of the actual left-opposite cone is the square's initial corner. -/
def spanConePtIso (S : CommutativeSquare C) : (spanCone S).pt ≅ S.left.left := by
  cases S
  exact Iso.refl _

lemma spanConePtIso_inv (S : CommutativeSquare C) :
    (spanConePtIso S).inv = 𝟙 S.left.left := by
  cases S
  rfl

@[simp]
lemma spanConePtIso_inv_comp_π_right (S : CommutativeSquare C) :
    (spanConePtIso S).inv ≫ (spanCone S).π.app (Opposite.op WalkingSpan.right) =
      S.left.hom := by
  cases S
  simp [spanConePtIso, spanCone, coneLeftOpOfCocone, cocone, op, span,
    Square.toArrowArrowFunctor', Square.fromArrowArrowFunctor', Square.op,
    Quiver.Hom.unop_op]

@[simp]
lemma spanConePtIso_inv_comp_π_left (S : CommutativeSquare C) :
    (spanConePtIso S).inv ≫ (spanCone S).π.app (Opposite.op WalkingSpan.left) =
      S.hom.left := by
  cases S
  simp [spanConePtIso, spanCone, coneLeftOpOfCocone, cocone, op, span,
    Square.toArrowArrowFunctor', Square.fromArrowArrowFunctor', Square.op,
    Quiver.Hom.unop_op]

/-- A square is a pullback exactly when its actual left-opposite cone is limiting. -/
def isLimitSpanConeOfIsPullback {S : CommutativeSquare C}
    (h : IsPullback S.left.hom S.hom.left S.hom.right S.right.hom) :
    IsLimit (spanCone S) := by
  exact isLimitConeLeftOpOfCocone (span (op S)) h.op.isColimit

/-- A square is a pullback if its actual left-opposite cone is limiting. -/
theorem isPullback_of_isLimit_spanCone {S : CommutativeSquare C}
    (hc : IsLimit (spanCone S)) :
    IsPullback S.left.hom S.hom.left S.hom.right S.right.hom := by
  have hpo : IsPushout (op S).hom.left (op S).left.hom (op S).right.hom
      (op S).hom.right :=
    IsPushout.of_isColimit (isColimitOfConeLeftOpOfCocone (span (op S)) hc)
  exact hpo.unop

private lemma isCofibrant_of_iso [ModelCategory C] {X Y : C} (e : X ≅ Y)
    (hY : IsCofibrant Y) : IsCofibrant X := by
  rw [isCofibrant_iff] at hY ⊢
  let _ : Cofibration (initial.to Y) := hY
  rw [show initial.to X = initial.to Y ≫ e.inv from by simp]
  infer_instance

/-- A pullback square whose sides are fibrations between fibrant objects. -/
structure IsFibrantPullback (S : CommutativeSquare C) [ModelCategory C] : Prop where
  isPullback : IsPullback S.left.hom S.hom.left S.hom.right S.right.hom
  fibrant₁ : IsFibrant S.left.left
  fibrant₂ : IsFibrant S.left.right
  fibrant₃ : IsFibrant S.right.left
  fibrant₄ : IsFibrant S.right.right
  fibration₁₂ : Fibration S.left.hom
  fibration₁₃ : Fibration S.hom.left
  fibration₂₄ : Fibration S.hom.right
  fibration₃₄ : Fibration S.right.hom

lemma IsFibrantPullback.isFibrant_cospan [ModelCategory C] {S : CommutativeSquare C}
    (h : IsFibrantPullback S) : IsFibrant (cospan S) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  apply (Injective.isFibrant_cospan_iff_rightOp (cospan S)).2
  apply isCofibrant_of_iso (Functor.leftOpRightOpIso (span (op S)))
  rw [Projective.isCofibrant_span_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₄
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₃
  · exact (Injective.isCofibrant_op_iff_isFibrant_unop).2 h.fibrant₂
  · exact (cofibration_op_iff _).2 h.fibration₃₄
  · exact (cofibration_op_iff _).2 h.fibration₂₄

/-- A pullback square with fibrant corners and fibration sides is homotopy cartesian. -/
theorem IsFibrantPullback.isHomotopyCartesian [ModelCategory C]
    [HasLimitsOfShape WalkingSpanᵒᵖ C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (h : IsFibrantPullback S) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  unfold IsHomotopyCartesian
  exact Quillen.isHomotopyLimitCone_of_isLimit L LJ Injective.weakEquivalences_cospan_def
    h.isFibrant_cospan (spanCone S) (isLimitSpanConeOfIsPullback h.isPullback)

/-- The opposite of a morphism of commutative squares. -/
def opMap {S T : CommutativeSquare C} (φ : S ⟶ T) : op T ⟶ op S := by
  refine CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk φ.right.right.op φ.left.right.op
      (Quiver.Hom.unop_inj (by
        simpa only [op, Square.op, Square.toArrowArrowFunctor', Square.fromArrowArrowFunctor',
          unop_comp, Quiver.Hom.unop_op, Arrow.comp_right, CategoryTheory.Arrow.mk_left,
          CategoryTheory.Arrow.mk_right, CategoryTheory.Arrow.mk_hom,
          CategoryTheory.Arrow.homMk_left, CategoryTheory.Arrow.homMk_right] using
          (congrArg (fun k : S.left ⟶ T.right ↦ k.right) φ.w).symm)))
    (CategoryTheory.Arrow.homMk φ.right.left.op φ.left.left.op
      (Quiver.Hom.unop_inj (by
        simpa only [op, Square.op, Square.toArrowArrowFunctor', Square.fromArrowArrowFunctor',
          unop_comp, Quiver.Hom.unop_op, Arrow.comp_left, CategoryTheory.Arrow.mk_left,
          CategoryTheory.Arrow.mk_right, CategoryTheory.Arrow.mk_hom,
          CategoryTheory.Arrow.homMk_left, CategoryTheory.Arrow.homMk_right] using
          (congrArg (fun k : S.left ⟶ T.right ↦ k.left) φ.w).symm))) ?_
  apply CategoryTheory.Arrow.hom_ext
  · apply Quiver.Hom.unop_inj
    -- The outer left compatibility is the bottom square of the cube.
    change S.right.hom ≫ φ.right.right = φ.right.left ≫ T.right.hom
    exact φ.right.w.symm
  · apply Quiver.Hom.unop_inj
    -- The outer right compatibility is the top square of the cube.
    change S.left.hom ≫ φ.left.right = φ.left.left ≫ T.left.hom
    exact φ.left.w.symm

/-- The map of noninitial cospans induced by a map of commutative squares. -/
abbrev cospanMap {S T : CommutativeSquare C} (φ : S ⟶ T) : cospan S ⟶ cospan T :=
  NatTrans.leftOp (spanMap (opMap φ))

lemma cone_postcompose_cospanMap {S T : CommutativeSquare C} (φ : S ⟶ T) :
    (Cone.postcompose (cospanMap φ)).obj (spanCone S) =
      (spanCone T).extend φ.left.left := by
  have htop : S.left.hom ≫ φ.left.right = φ.left.left ≫ T.left.hom := φ.left.w.symm
  have hleft₀ := congrArg (fun k : S.left ⟶ T.right ↦ k.left) φ.w
  have hleft : S.hom.left ≫ φ.right.left = φ.left.left ≫ T.hom.left := by
    simpa only [Arrow.comp_left] using hleft₀.symm
  simp only [spanCone, Cone.postcompose, Cone.extend, Cone.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  apply NatTrans.ext
  funext j
  rcases j with ⟨(_ | _ | _)⟩
  · change (S.hom.left ≫ S.right.hom) ≫ φ.right.right =
      φ.left.left ≫ (T.hom.left ≫ T.right.hom)
    rw [Category.assoc, φ.right.w.symm, ← Category.assoc, hleft, Category.assoc]
  · change S.hom.left ≫ φ.right.left = φ.left.left ≫ T.hom.left
    exact hleft
  · change S.left.hom ≫ φ.left.right = φ.left.left ≫ T.left.hom
    exact htop

lemma weakEquivalence_cospanMap_app [ModelCategory C] {S T : CommutativeSquare C}
    (φ : S ⟶ T) (hφ : WeakEquivalence φ) (j : WalkingSpanᵒᵖ) :
    WeakEquivalence ((cospanMap φ).app j) := by
  rw [Projective.weakEquivalence_square_iff] at hφ
  rcases hφ with ⟨⟨_h₁, h₃⟩, h₂, h₄⟩
  rcases j with ⟨(_ | _ | _)⟩
  · change WeakEquivalence φ.right.right
    exact h₄
  · change WeakEquivalence φ.right.left
    exact h₂
  · change WeakEquivalence φ.left.right
    exact h₃

/-- Homotopy-cartesianness is invariant under a levelwise weak equivalence of squares. -/
theorem isHomotopyCartesian_iff_of_weakEquivalence [ModelCategory C]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S T : CommutativeSquare C} (φ : S ⟶ T) (hφ : WeakEquivalence φ) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCartesian (weakEquivalences C) L LJ T := by
  have hinitial : weakEquivalences C φ.left.left :=
    (weakEquivalence_iff _).1 ((Projective.weakEquivalence_square_iff φ).1 hφ).1.1
  unfold IsHomotopyCartesian
  rw [← isHomotopyLimitCone_extend_iff (weakEquivalences C) L LJ
    (spanCone T) φ.left.left hinitial]
  rw [← cone_postcompose_cospanMap φ]
  exact (isHomotopyLimitCone_postcompose_iff (weakEquivalences C) L LJ
    (cospanMap φ) (fun j ↦ (weakEquivalence_iff _).1
      (weakEquivalence_cospanMap_app φ hφ j)) (spanCone S)).symm

/-- The pullback square obtained from a span in the opposite category. -/
noncomputable abbrev pullbackSquare [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (G : WalkingSpan ⥤ Cᵒᵖ) : CommutativeSquare C :=
  Square.toArrowArrowFunctor'.obj
    { X₁ := (colimit G).unop
      X₂ := (G.obj WalkingSpan.right).unop
      X₃ := (G.obj WalkingSpan.left).unop
      X₄ := (G.obj WalkingSpan.zero).unop
      f₁₂ := (colimit.ι G WalkingSpan.right).unop
      f₁₃ := (colimit.ι G WalkingSpan.left).unop
      f₂₄ := (G.map WalkingSpan.Hom.snd).unop
      f₃₄ := (G.map WalkingSpan.Hom.fst).unop
      fac := by
        apply Quiver.Hom.op_inj
        simp }

lemma isFibrant_of_iso [ModelCategory C] {X Y : C} (e : X ≅ Y)
    (hX : IsFibrant X) : IsFibrant Y := by
  rw [isFibrant_iff] at hX ⊢
  let _ : Fibration (terminal.from X) := hX
  rw [show terminal.from Y = e.inv ≫ terminal.from X from by simp]
  infer_instance

lemma isFibrantPullback_pullbackSquare [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ] {G : WalkingSpan ⥤ Cᵒᵖ}
    (hF : IsFibrant G.leftOp) : IsFibrantPullback (pullbackSquare G) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  have hR := (Injective.isFibrant_cospan_iff G.leftOp).1 hF
  have hpo : IsPullback (pullbackSquare G).left.hom (pullbackSquare G).hom.left
      (pullbackSquare G).hom.right (pullbackSquare G).right.hom := by
    exact (IsPushout.of_isColimit_cocone (colimit.isColimit G)).unop
  refine
    { isPullback := hpo
      fibrant₁ := isFibrant_of_iso (limitLeftOpIsoUnopColimit G) (Quillen.isFibrant_limit hF)
      fibrant₂ := hR.1.2.2
      fibrant₃ := hR.1.2.1
      fibrant₄ := hR.1.1
      fibration₁₂ := ?_
      fibration₁₃ := ?_
      fibration₂₄ := hR.2.2
      fibration₃₄ := hR.2.1 }
  · exact (fibration_iff _).2
      (MorphismProperty.of_isPullback hpo.flip ((fibration_iff _).1 hR.2.1))
  · exact (fibration_iff _).2
      (MorphismProperty.of_isPullback hpo ((fibration_iff _).1 hR.2.2))

/-- The map to the pullback square of a resolution of the noninitial cospan. -/
noncomputable abbrev pullbackSquareMap [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (τ : cospan S ⟶ G.leftOp) :
    S ⟶ pullbackSquare G := by
  exact CategoryTheory.Arrow.homMk
    (CategoryTheory.Arrow.homMk
      (show S.left.left ⟶ (pullbackSquare G).left.left from
        ((spanConePtIso S).inv ≫ limit.lift G.leftOp ((Cone.postcompose τ).obj (spanCone S))) ≫
          (limitLeftOpIsoUnopColimit G).hom)
      (τ.app (Opposite.op WalkingSpan.right)) (by
        change (((spanConePtIso S).inv ≫
          limit.lift G.leftOp ((Cone.postcompose τ).obj (spanCone S))) ≫
            (limitLeftOpIsoUnopColimit G).hom) ≫ (colimit.ι G WalkingSpan.right).unop =
          S.left.hom ≫ τ.app (Opposite.op WalkingSpan.right)
        simp only [Category.assoc, limitLeftOpIsoUnopColimit_hom_comp_ι, limit.lift_π]
        change (spanConePtIso S).inv ≫
          ((spanCone S).π.app (Opposite.op WalkingSpan.right) ≫
            τ.app (Opposite.op WalkingSpan.right)) = _
        rw [← Category.assoc, spanConePtIso_inv_comp_π_right]
        rfl))
    (CategoryTheory.Arrow.homMk (τ.app (Opposite.op WalkingSpan.left))
      (τ.app (Opposite.op WalkingSpan.zero))
      (τ.naturality (Quiver.Hom.op WalkingSpan.Hom.fst)).symm)
    (by
      apply CategoryTheory.Arrow.hom_ext
      · simp only [Arrow.comp_left]
        change (((spanConePtIso S).inv ≫
          limit.lift G.leftOp ((Cone.postcompose τ).obj (spanCone S))) ≫
            (limitLeftOpIsoUnopColimit G).hom) ≫ (colimit.ι G WalkingSpan.left).unop =
          S.hom.left ≫ τ.app (Opposite.op WalkingSpan.left)
        simp only [Category.assoc, limitLeftOpIsoUnopColimit_hom_comp_ι, limit.lift_π]
        change (spanConePtIso S).inv ≫
          ((spanCone S).π.app (Opposite.op WalkingSpan.left) ≫
            τ.app (Opposite.op WalkingSpan.left)) = _
        rw [← Category.assoc, spanConePtIso_inv_comp_π_left]
        rfl
      · exact (τ.naturality (Quiver.Hom.op WalkingSpan.Hom.snd)).symm)

/-- A square is homotopy cartesian exactly when the initial component of its explicit
fibrant-pullback resolution is a weak equivalence. -/
theorem isHomotopyCartesian_iff_pullbackSquareMap [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (hF : IsFibrant G.leftOp)
    (τ : cospan S ⟶ G.leftOp) (hτ : WeakEquivalence τ) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S ↔
      WeakEquivalence (pullbackSquareMap τ).left.left := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let _ : (constLimAdj (J := WalkingSpanᵒᵖ) (C := C)).IsQuillen :=
    Injective.limitConstAdjIsQuillen
  -- The initial component is the induced lift followed by the limit/colimit comparison.
  change IsHomotopyLimitCone (weakEquivalences C) L LJ (spanCone S) ↔
    WeakEquivalence (((spanConePtIso S).inv ≫
      limit.lift G.leftOp ((Cone.postcompose τ).obj (spanCone S))) ≫
      (limitLeftOpIsoUnopColimit G).hom)
  rw [weakEquivalence_postcomp_iff, weakEquivalence_precomp_iff]
  exact Quillen.isHomotopyLimitCone_iff_weakEquivalence_limit_lift_postcompose
    L LJ Injective.weakEquivalences_cospan_def τ hτ hF (spanCone S)

/-- The standard fibrant resolution of a square's noninitial cospan. -/
noncomputable abbrev standardCospanResolution [ModelCategory C]
    (S : CommutativeSquare C) : WalkingSpan ⥤ Cᵒᵖ := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let R : WalkingSpanᵒᵖ ⥤ C := FibrantObject.HoCat.resolutionObj (cospan S)
  exact R.rightOp

/-- The levelwise weak equivalence to the standard fibrant cospan resolution. -/
noncomputable abbrev standardCospanResolutionMap [ModelCategory C]
    (S : CommutativeSquare C) : cospan S ⟶ (standardCospanResolution S).leftOp := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  let R : WalkingSpanᵒᵖ ⥤ C := FibrantObject.HoCat.resolutionObj (cospan S)
  exact FibrantObject.HoCat.iResolutionObj (cospan S) ≫ (Functor.rightOpLeftOpIso R).inv

lemma weakEquivalence_standardCospanResolutionMap [ModelCategory C]
    (S : CommutativeSquare C) : WeakEquivalence (standardCospanResolutionMap S) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  dsimp [standardCospanResolutionMap]
  infer_instance

lemma weakEquivalence_standardCospanResolutionMap_app [ModelCategory C]
    (S : CommutativeSquare C) (j : WalkingSpanᵒᵖ) :
    WeakEquivalence ((standardCospanResolutionMap S).app j) := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) := Injective.ModelCategory.cospan
  have h := weakEquivalence_standardCospanResolutionMap S
  rw [weakEquivalence_iff, Injective.weakEquivalences_cospan_def] at h
  exact (weakEquivalence_iff _).2 (h j)

/-- A homotopy-cartesian square has an actual weak-equivalence resolution by a fibrant
pullback square. -/
theorem exists_fibrantPullback_weakEquivalence [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (hS : IsHomotopyCartesian (weakEquivalences C) L LJ S) :
    ∃ P : CommutativeSquare C, IsFibrantPullback P ∧ ∃ φ : S ⟶ P, WeakEquivalence φ := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
    Injective.ModelCategory.cospan
  let R : WalkingSpanᵒᵖ ⥤ C := FibrantObject.HoCat.resolutionObj (cospan S)
  let G := standardCospanResolution S
  let τ := standardCospanResolutionMap S
  have hR : IsFibrant R := by dsimp [R]; infer_instance
  have hG : IsFibrant G.leftOp := isFibrant_of_iso (Functor.rightOpLeftOpIso R).symm hR
  have hτ := weakEquivalence_standardCospanResolutionMap S
  refine ⟨pullbackSquare G, isFibrantPullback_pullbackSquare hG,
    pullbackSquareMap τ, ?_⟩
  rw [Projective.weakEquivalence_square_iff]
  exact ⟨⟨(isHomotopyCartesian_iff_pullbackSquareMap L LJ hG τ hτ).1 hS,
    weakEquivalence_standardCospanResolutionMap_app S (Opposite.op WalkingSpan.right)⟩,
    weakEquivalence_standardCospanResolutionMap_app S (Opposite.op WalkingSpan.left),
    weakEquivalence_standardCospanResolutionMap_app S (Opposite.op WalkingSpan.zero)⟩

lemma IsFibrantPullback.transpose [ModelCategory C] {S : CommutativeSquare C}
    (h : IsFibrantPullback S) : IsFibrantPullback (transpose S) := by
  exact
    { isPullback := h.isPullback.flip
      fibrant₁ := h.fibrant₁
      fibrant₂ := h.fibrant₃
      fibrant₃ := h.fibrant₂
      fibrant₄ := h.fibrant₄
      fibration₁₂ := h.fibration₁₃
      fibration₁₃ := h.fibration₁₂
      fibration₂₄ := h.fibration₃₄
      fibration₃₄ := h.fibration₂₄ }

/-- Homotopy-cartesianness passes to the actual transpose of a square. -/
theorem isHomotopyCartesian_transpose [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (hS : IsHomotopyCartesian (weakEquivalences C) L LJ S) :
    IsHomotopyCartesian (weakEquivalences C) L LJ (transpose S) := by
  obtain ⟨P, hP, φ, hφ⟩ := exists_fibrantPullback_weakEquivalence L LJ hS
  have hφ' := weakEquivalence_transposeFunctor_map φ hφ
  apply (isHomotopyCartesian_iff_of_weakEquivalence L LJ
    (transposeFunctor.map φ) hφ').2
  exact hP.transpose.isHomotopyCartesian L LJ

/-- A square is homotopy cartesian exactly when its actual transpose is. -/
theorem isHomotopyCartesian_transpose_iff [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    (S : CommutativeSquare C) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S ↔
      IsHomotopyCartesian (weakEquivalences C) L LJ (transpose S) :=
  ⟨isHomotopyCartesian_transpose L LJ, fun h ↦ by
    simpa only [transpose_transpose] using isHomotopyCartesian_transpose L LJ h⟩

@[reassoc]
lemma pullbackSquareMap_fac_top [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} {G : WalkingSpan ⥤ Cᵒᵖ} (τ : cospan S ⟶ G.leftOp) :
    (pullbackSquareMap τ).left.left ≫ (pullbackSquare G).left.hom =
      S.left.hom ≫ τ.app (Opposite.op WalkingSpan.right) :=
  (pullbackSquareMap τ).left.w

private lemma weakEquivalence_pullbackTop_of_bottom [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    {S : CommutativeSquare C} (h₃₄ : WeakEquivalence S.right.hom) :
    WeakEquivalence (pullbackSquare (standardCospanResolution S)).left.hom := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
    Injective.ModelCategory.cospan
  let G := standardCospanResolution S
  let τ := standardCospanResolutionMap S
  have hP := isFibrantPullback_pullbackSquare
    (G := G) (isFibrant_of_iso (Functor.rightOpLeftOpIso
      (FibrantObject.HoCat.resolutionObj (cospan S))).symm (by infer_instance))
  have hτ := weakEquivalence_standardCospanResolutionMap_app S
  have h₁ : WeakEquivalence (G.leftOp.map (Quiver.Hom.op WalkingSpan.Hom.fst)) := by
    rw [weakEquivalence_iff]
    apply (weakEquivalences C).of_precomp _ _
      ((weakEquivalence_iff _).1 (hτ (Opposite.op WalkingSpan.left)))
    rw [← τ.naturality]
    exact (weakEquivalences C).comp_mem _ _ ((weakEquivalence_iff _).1 h₃₄)
      ((weakEquivalence_iff _).1 (hτ (Opposite.op WalkingSpan.zero)))
  have ht : trivialFibrations C (pullbackSquare G).left.hom :=
    MorphismProperty.of_isPullback hP.isPullback.flip
      ((mem_trivialFibrations_iff _).2 ⟨hP.fibration₃₄, h₁⟩)
  exact (weakEquivalence_iff _).2 ht.2

/-- A square whose horizontal maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_horizontal [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (h₁₂ : WeakEquivalence S.left.hom)
    (h₃₄ : WeakEquivalence S.right.hom) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
    Injective.ModelCategory.cospan
  let G := standardCospanResolution S
  let τ := standardCospanResolutionMap S
  have hG : IsFibrant G.leftOp := isFibrant_of_iso (Functor.rightOpLeftOpIso
    (FibrantObject.HoCat.resolutionObj (cospan S))).symm (by infer_instance)
  have hτ := weakEquivalence_standardCospanResolutionMap S
  apply (isHomotopyCartesian_iff_pullbackSquareMap L LJ hG τ hτ).2
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_postcomp _ _
    ((weakEquivalence_iff _).1 (weakEquivalence_pullbackTop_of_bottom h₃₄))
  rw [pullbackSquareMap_fac_top]
  exact (weakEquivalences C).comp_mem _ _ ((weakEquivalence_iff _).1 h₁₂)
    ((weakEquivalence_iff _).1
      (weakEquivalence_standardCospanResolutionMap_app S (Opposite.op WalkingSpan.right)))

/-- A square whose vertical maps are weak equivalences is homotopy cartesian. -/
theorem isHomotopyCartesian_of_weakEquivalence_vertical [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C} (h₁₃ : WeakEquivalence S.hom.left)
    (h₂₄ : WeakEquivalence S.hom.right) :
    IsHomotopyCartesian (weakEquivalences C) L LJ S := by
  apply (isHomotopyCartesian_transpose_iff L LJ S).2
  exact isHomotopyCartesian_of_weakEquivalence_horizontal L LJ h₁₃ h₂₄

/-- In a homotopy-cartesian square, weakness of the bottom map implies weakness of the top. -/
theorem weakEquivalence_top_of_isHomotopyCartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCartesian (weakEquivalences C) L LJ S)
    (h₃₄ : WeakEquivalence S.right.hom) : WeakEquivalence S.left.hom := by
  let _ : ModelCategory (WalkingSpanᵒᵖ ⥤ C) :=
    Injective.ModelCategory.cospan
  let G := standardCospanResolution S
  let τ := standardCospanResolutionMap S
  have hG : IsFibrant G.leftOp := isFibrant_of_iso (Functor.rightOpLeftOpIso
    (FibrantObject.HoCat.resolutionObj (cospan S))).symm (by infer_instance)
  have hτ := weakEquivalence_standardCospanResolutionMap S
  have hq := (isHomotopyCartesian_iff_pullbackSquareMap L LJ hG τ hτ).1 hS
  rw [weakEquivalence_iff]
  apply (weakEquivalences C).of_postcomp _ _
    ((weakEquivalence_iff _).1
      (weakEquivalence_standardCospanResolutionMap_app S (Opposite.op WalkingSpan.right)))
  have hc := (weakEquivalences C).comp_mem _ _ ((weakEquivalence_iff _).1 hq)
    ((weakEquivalence_iff _).1 (weakEquivalence_pullbackTop_of_bottom h₃₄))
  rwa [pullbackSquareMap_fac_top (G := standardCospanResolution S) τ] at hc

/-- In a homotopy-cartesian square, weakness of the right map implies weakness of the left. -/
theorem weakEquivalence_left_of_isHomotopyCartesian [ModelCategory C]
    [HasColimitsOfShape WalkingSpan Cᵒᵖ]
    (L : C ⥤ D) [L.IsLocalization (weakEquivalences C)]
    (LJ : (WalkingSpanᵒᵖ ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((weakEquivalences C).functorCategory WalkingSpanᵒᵖ)]
    {S : CommutativeSquare C}
    (hS : IsHomotopyCartesian (weakEquivalences C) L LJ S)
    (h₂₄ : WeakEquivalence S.hom.right) : WeakEquivalence S.hom.left := by
  exact weakEquivalence_top_of_isHomotopyCartesian L LJ
    ((isHomotopyCartesian_transpose_iff L LJ S).1 hS) h₂₄

end HomotopicalAlgebra.Projective.CommutativeSquare
