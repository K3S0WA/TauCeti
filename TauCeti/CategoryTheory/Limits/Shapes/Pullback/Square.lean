/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-!
# The span and the cospan of a commutative square

A map of commutative squares induces a map between the spans formed by their initial and
intermediate corners, and a map between the cospans formed by their intermediate and terminal
corners. This file defines both and describes how they act on the pushout cocone and the pullback
cone of a square. It also describes these for the transpose of a square, in terms of the equivalence
of the index category that exchanges the two legs.

## Main declarations

* `CategoryTheory.Square.spanMap`, `CategoryTheory.Square.cospanMap`: the maps of spans and cospans
  induced by a map of squares.
* `CategoryTheory.Limits.walkingSpanSwap`, `CategoryTheory.Limits.walkingCospanSwap`: the
  equivalences that exchange the two legs of a span and of a cospan.
* `CategoryTheory.Square.precompose_whisker_walkingSpanSwap`,
  `CategoryTheory.Square.postcompose_whisker_walkingCospanSwap`: the pushout cocone and the pullback
  cone of the transpose of a square.
-/

public section

universe v u

namespace CategoryTheory

namespace Limits

/-- The equivalence of the walking span which exchanges its two targets. -/
-- Exposed because the types of the lemmas on morphisms use the values on objects.
@[expose]
def walkingSpanSwap : WalkingSpan ≌ WalkingSpan :=
  WidePushoutShape.equivalenceOfEquiv _ WalkingPair.swap

@[simp]
lemma walkingSpanSwap_functor_obj_zero : walkingSpanSwap.functor.obj .zero = .zero := rfl

@[simp]
lemma walkingSpanSwap_functor_obj_left : walkingSpanSwap.functor.obj .left = .right := rfl

@[simp]
lemma walkingSpanSwap_functor_obj_right : walkingSpanSwap.functor.obj .right = .left := rfl

@[simp]
lemma walkingSpanSwap_functor_map_fst :
    walkingSpanSwap.functor.map WalkingSpan.Hom.fst = WalkingSpan.Hom.snd := rfl

@[simp]
lemma walkingSpanSwap_functor_map_snd :
    walkingSpanSwap.functor.map WalkingSpan.Hom.snd = WalkingSpan.Hom.fst := rfl

/-- The equivalence of the walking cospan which exchanges its two sources. -/
-- Exposed because the types of the lemmas on morphisms use the values on objects.
@[expose]
def walkingCospanSwap : WalkingCospan ≌ WalkingCospan :=
  WidePullbackShape.equivalenceOfEquiv _ WalkingPair.swap

@[simp]
lemma walkingCospanSwap_functor_obj_one : walkingCospanSwap.functor.obj .one = .one := rfl

@[simp]
lemma walkingCospanSwap_functor_obj_left : walkingCospanSwap.functor.obj .left = .right := rfl

@[simp]
lemma walkingCospanSwap_functor_obj_right : walkingCospanSwap.functor.obj .right = .left := rfl

@[simp]
lemma walkingCospanSwap_functor_map_inl :
    walkingCospanSwap.functor.map WalkingCospan.Hom.inl = WalkingCospan.Hom.inr := rfl

@[simp]
lemma walkingCospanSwap_functor_map_inr :
    walkingCospanSwap.functor.map WalkingCospan.Hom.inr = WalkingCospan.Hom.inl := rfl

end Limits

namespace Square

open Limits

variable {C : Type u} [Category.{v} C] {S T U : Square C}

/-! ### The span and the pushout cocone -/

/-- The map of spans induced by a map of squares. -/
def spanMap (φ : S ⟶ T) : span S.f₁₂ S.f₁₃ ⟶ span T.f₁₂ T.f₁₃ :=
  spanHomMk φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂ φ.comm₁₃

@[simp]
lemma spanMap_app_zero (φ : S ⟶ T) : (spanMap φ).app .zero = φ.τ₁ := (rfl)

@[simp]
lemma spanMap_app_left (φ : S ⟶ T) : (spanMap φ).app .left = φ.τ₂ := (rfl)

@[simp]
lemma spanMap_app_right (φ : S ⟶ T) : (spanMap φ).app .right = φ.τ₃ := (rfl)

@[simp]
lemma spanMap_id (S : Square C) : spanMap (𝟙 S) = 𝟙 _ := by
  ext (_ | _ | _) <;> simp

@[simp, reassoc]
lemma spanMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) : spanMap (φ ≫ ψ) = spanMap φ ≫ spanMap ψ := by
  ext (_ | _ | _) <;> simp

instance (φ : S ⟶ T) [IsIso φ] : IsIso (spanMap φ) :=
  ⟨spanMap (inv φ), by rw [← spanMap_comp, IsIso.hom_inv_id, spanMap_id],
    by rw [← spanMap_comp, IsIso.inv_hom_id, spanMap_id]⟩

/-- For a map of squares `φ : S ⟶ T`, the pushout cocone of `T` restricted to the span of `S` is the
pushout cocone of `S` extended by the map of terminal corners. -/
lemma precompose_spanMap_pushoutCocone (φ : S ⟶ T) :
    (Cocone.precompose (spanMap φ)).obj T.pushoutCocone = S.pushoutCocone.extend φ.τ₄ := by
  refine congrArg (Cocone.mk T.X₄) (NatTrans.ext (funext ?_))
  rintro (_ | _ | _) <;> simp

/-- The pushout cocone of the transpose of a square is that of the square, restricted along the
exchange of the two legs of the span. -/
lemma precompose_whisker_walkingSpanSwap (sq : Square C) :
    (Cocone.precompose (diagramIsoSpan (walkingSpanSwap.functor ⋙ span sq.f₁₂ sq.f₁₃)).inv).obj
      (sq.pushoutCocone.whisker walkingSpanSwap.functor) = sq.flip.pushoutCocone := by
  refine congrArg (Cocone.mk sq.X₄) (NatTrans.ext (funext ?_))
  -- The components of `diagramIsoSpan` are identities by definition.
  rintro (_ | _ | _)
  exacts [(Category.id_comp _).trans sq.fac, Category.id_comp _, Category.id_comp _]

/-! ### The cospan and the pullback cone -/

/-- The map of cospans induced by a map of squares. -/
def cospanMap (φ : S ⟶ T) : cospan S.f₂₄ S.f₃₄ ⟶ cospan T.f₂₄ T.f₃₄ :=
  cospanHomMk φ.τ₄ φ.τ₂ φ.τ₃ φ.comm₂₄ φ.comm₃₄

@[simp]
lemma cospanMap_app_one (φ : S ⟶ T) : (cospanMap φ).app .one = φ.τ₄ := (rfl)

@[simp]
lemma cospanMap_app_left (φ : S ⟶ T) : (cospanMap φ).app .left = φ.τ₂ := (rfl)

@[simp]
lemma cospanMap_app_right (φ : S ⟶ T) : (cospanMap φ).app .right = φ.τ₃ := (rfl)

@[simp]
lemma cospanMap_id (S : Square C) : cospanMap (𝟙 S) = 𝟙 _ := by
  ext (_ | _ | _) <;> simp

@[simp, reassoc]
lemma cospanMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) :
    cospanMap (φ ≫ ψ) = cospanMap φ ≫ cospanMap ψ := by
  ext (_ | _ | _) <;> simp

instance (φ : S ⟶ T) [IsIso φ] : IsIso (cospanMap φ) :=
  ⟨cospanMap (inv φ), by rw [← cospanMap_comp, IsIso.hom_inv_id, cospanMap_id],
    by rw [← cospanMap_comp, IsIso.inv_hom_id, cospanMap_id]⟩

/-- For a map of squares `φ : S ⟶ T`, the pullback cone of `S` composed with the map to the cospan
of `T` is the pullback cone of `T` extended by the map of initial corners. -/
lemma postcompose_cospanMap_pullbackCone (φ : S ⟶ T) :
    (Cone.postcompose (cospanMap φ)).obj S.pullbackCone = T.pullbackCone.extend φ.τ₁ := by
  refine congrArg (Cone.mk S.X₁) (NatTrans.ext (funext ?_))
  rintro (_ | _ | _) <;> simp

/-- The pullback cone of the transpose of a square is that of the square, restricted along the
exchange of the two legs of the cospan. -/
lemma postcompose_whisker_walkingCospanSwap (sq : Square C) :
    (Cone.postcompose (diagramIsoCospan (walkingCospanSwap.functor ⋙ cospan sq.f₂₄ sq.f₃₄)).hom).obj
      (sq.pullbackCone.whisker walkingCospanSwap.functor) = sq.flip.pullbackCone := by
  refine congrArg (Cone.mk sq.X₁) (NatTrans.ext (funext ?_))
  -- The components of `diagramIsoCospan` are identities by definition.
  rintro (_ | _ | _)
  exacts [(Category.comp_id _).trans sq.fac, Category.comp_id _, Category.comp_id _]

end Square

end CategoryTheory
