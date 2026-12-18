/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Cloven

/-!
# Composition with a cloven right map

Given a cloven right map `g` and a map `f` in the right class of a weak factorization system,
the composite `f ≫ g` carries a cloven right structure. Its retraction is a lift of the first
factor of `f ≫ g` against `f`. The square `(f, 𝟙)` is a morphism from the composite to the
original cloven right map.

This is dual to GKR Lemma 2.12. Only the given weak factorization system and its functorial
factorization are used.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}
  (F : FunctorialFactorizationData L R) (B : ClovR F) {X : C}

/-- The square `(f, 𝟙)` from `f ≫ B.obj.hom` to the underlying arrow of `B`. -/
def compSquare (f : X ⟶ B.obj.left) : Arrow.mk (f ≫ B.obj.hom) ⟶ B.obj :=
  Arrow.homMk f (𝟙 B.obj.right) (Category.comp_id _).symm

@[simp]
lemma compSquare_left (f : X ⟶ B.obj.left) : (compSquare F B f).left = f :=
  rfl

@[simp]
lemma compSquare_right (f : X ⟶ B.obj.left) :
    (compSquare F B f).right = 𝟙 B.obj.right :=
  rfl

/-- The lifting square whose diagonal is the retraction for the composite. -/
theorem compLiftSquare (f : X ⟶ B.obj.left) :
    CommSq (𝟙 X) (F.i.app (Arrow.mk (f ≫ B.obj.hom))) f
      (F.Z.map (compSquare F B f) ≫ retractionMap B) := by
  constructor
  calc
    𝟙 X ≫ f = f := Category.id_comp _
    _ = f ≫ 𝟙 B.obj.left := (Category.comp_id _).symm
    _ = f ≫ (F.i.app B.obj ≫ retractionMap B) := by rw [i_retractionMap]
    _ = (f ≫ F.i.app B.obj) ≫ retractionMap B := (Category.assoc _ _ _).symm
    _ = (F.i.app (Arrow.mk (f ≫ B.obj.hom)) ≫ F.Z.map (compSquare F B f)) ≫
        retractionMap B := by
      have h : Arrow.leftFunc.map (compSquare F B f) = f := compSquare_left F B f
      rw [← F.i.naturality, h]
    _ = F.i.app (Arrow.mk (f ≫ B.obj.hom)) ≫
        (F.Z.map (compSquare F B f) ≫ retractionMap B) := Category.assoc _ _ _

/-- The first factor of the composite lifts against `f` in the given weak factorization system. -/
lemma hasLiftingProperty_i_comp [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    HasLiftingProperty (F.i.app (Arrow.mk (f ≫ B.obj.hom))) f :=
  hasLiftingProperty_of_wfs _ _ (F.hi _) hf

/-- A chosen lift structure for the composite's lifting square. -/
noncomputable def compLiftStruct [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (compLiftSquare F B f).LiftStruct :=
  ((hasLiftingProperty_i_comp F B f hf).sq_hasLift (compLiftSquare F B f)).exists_lift.some

/-- The chosen retraction of the first factor of `f ≫ B.obj.hom`. -/
noncomputable def compRetraction [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    F.Z.obj (Arrow.mk (f ≫ B.obj.hom)) ⟶ X :=
  (compLiftStruct F B f hf).l

/-- The chosen lift structure has the public composite retraction as its underlying map. -/
@[simp]
lemma compLiftStruct_l [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (compLiftStruct F B f hf).l = compRetraction F B f hf :=
  rfl

/-- The left triangle of the chosen lift is the first cloven-right equation. -/
@[simp]
lemma i_compRetraction [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    F.i.app (Arrow.mk (f ≫ B.obj.hom)) ≫ compRetraction F B f hf = 𝟙 X :=
  (compLiftStruct F B f hf).fac_left

/-- The right triangle of the chosen lift. -/
@[simp]
lemma compRetraction_f [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    compRetraction F B f hf ≫ f = F.Z.map (compSquare F B f) ≫ retractionMap B :=
  (compLiftStruct F B f hf).fac_right

/-- The chosen retraction computes the composite's second factor. -/
lemma compRetraction_hom [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    compRetraction F B f hf ≫ (f ≫ B.obj.hom) =
      F.p.app (Arrow.mk (f ≫ B.obj.hom)) := by
  calc
    compRetraction F B f hf ≫ (f ≫ B.obj.hom) =
        (compRetraction F B f hf ≫ f) ≫ B.obj.hom := (Category.assoc _ _ _).symm
    _ = (F.Z.map (compSquare F B f) ≫ retractionMap B) ≫ B.obj.hom := by
      rw [compRetraction_f]
    _ = F.Z.map (compSquare F B f) ≫ (retractionMap B ≫ B.obj.hom) :=
      Category.assoc _ _ _
    _ = F.Z.map (compSquare F B f) ≫ F.p.app B.obj := by rw [retractionMap_hom]
    _ = F.p.app (Arrow.mk (f ≫ B.obj.hom)) ≫ 𝟙 B.obj.right := by
      have h : Arrow.rightFunc.map (compSquare F B f) = 𝟙 B.obj.right :=
        compSquare_right F B f
      rw [F.p.naturality, h]
    _ = F.p.app (Arrow.mk (f ≫ B.obj.hom)) := Category.comp_id _

/-- The cloven right structure on the composite of `f` with `B.obj.hom`. -/
noncomputable def comp [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) : ClovR F :=
  ofRetraction F (Arrow.mk (f ≫ B.obj.hom)) (compRetraction F B f hf)
    (i_compRetraction F B f hf) (compRetraction_hom F B f hf)

@[simp]
lemma comp_obj [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (comp F B f hf).obj = Arrow.mk (f ≫ B.obj.hom) :=
  rfl

@[simp]
lemma comp_str_left [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (comp F B f hf).str.left = compRetraction F B f hf :=
  rfl

@[simp]
lemma comp_str_right [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (comp F B f hf).str.right = 𝟙 B.obj.right :=
  rfl

@[simp]
lemma comp_retractionMap [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    retractionMap (comp F B f hf) = compRetraction F B f hf :=
  rfl

@[simp]
lemma forget_comp_obj [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (forget F).obj (comp F B f hf) = Arrow.mk (f ≫ B.obj.hom) :=
  rfl

/-- The square `(f, 𝟙)` as a morphism from the composite cloven right map to `B`. -/
noncomputable def compHom [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) : comp F B f hf ⟶ B :=
  homMk (compSquare F B f) (compRetraction_f F B f hf).symm

@[simp]
lemma compHom_f [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (compHom F B f hf).f = compSquare F B f :=
  rfl

@[simp]
lemma compHom_left [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (compHom F B f hf).f.left = f :=
  rfl

@[simp]
lemma compHom_right [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (compHom F B f hf).f.right = 𝟙 B.obj.right :=
  rfl

@[simp]
lemma forget_compHom [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    (forget F).map (compHom F B f hf) = compSquare F B f :=
  rfl

/-- Retraction compatibility for the public composite morphism. -/
lemma compHom_naturality [IsWeakFactorizationSystem L R]
    (f : X ⟶ B.obj.left) (hf : R f) :
    F.Z.map (compHom F B f hf).f ≫ retractionMap B =
      retractionMap (comp F B f hf) ≫ (compHom F B f hf).f.left :=
  retractionMap_naturality (compHom F B f hf)

end CategoryTheory.MorphismProperty.FunctorialFactorizationData.ClovR
