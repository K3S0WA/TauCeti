/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CodomainRecognition
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4
public import TauCeti.CategoryTheory.MorphismProperty.Realization

/-!
# The factorization and raw right monad in strict recognition

A codomain-normalized monad determines its own functorial factorization.  This file exposes that
factorization and proves that the monad is precisely the raw `Prop4.RightMonad` extending its
pointed second factor.  No AWFS, first-factor comultiplication, or distributive law is assumed.
The unrestricted property arguments are separated from the later canonical realized-class
packaging; they occur only in the two membership fields required by Mathlib's factorization data.
-/

public section

namespace CategoryTheory.Monad.IdentityConnectedData

open CategoryTheory
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad (Arrow C)}
  (D : IdentityConnectedData T)

/-- The middle object of the factorization determined by a normalized monad. -/
abbrev factorizationZ : Arrow C ⥤ C :=
  D.normalizedMonad.toFunctor ⋙ Arrow.leftFunc

/-- The first factor is the left component of the normalized monad unit. -/
@[expose] def factorizationI : Arrow.leftFunc ⟶ D.factorizationZ where
  app f := (D.normalizedMonad.η.app f).left
  naturality {_ _} φ := congrArg Arrow.Hom.left (D.normalizedMonad.η.naturality φ)

/-- The second factor is the normalized arrow itself. -/
@[expose] def factorizationP : D.factorizationZ ⟶ Arrow.rightFunc where
  app f := (D.normalizedMonad.obj f).hom
  naturality {_ _} φ := (D.normalizedMonad.map φ).w

@[simp] lemma factorizationZ_obj (f : Arrow C) :
    D.factorizationZ.obj f = (D.normalizedMonad.obj f).left := rfl

@[simp] lemma factorizationI_app (f : Arrow C) :
    D.factorizationI.app f = (D.normalizedMonad.η.app f).left := rfl

@[simp] lemma factorizationP_app (f : Arrow C) :
    D.factorizationP.app f = (D.normalizedMonad.obj f).hom := rfl

/-- The two factors compose to the input arrow. -/
lemma factorization_fac : D.factorizationI ≫ D.factorizationP = Arrow.leftToRight := by
  ext f
  simp only [NatTrans.comp_app, factorizationI_app, factorizationP_app,
    Arrow.leftToRight_app]
  have h := (D.normalizedMonad.η.app f).w
  rw [D.normalizedMonad_η_app_right] at h
  exact h.trans (Category.comp_id f.hom)

/-- Package the normalized factorization with explicitly supplied class memberships. -/
@[expose] def factorizationData {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    FunctorialFactorizationData L R where
  Z := D.factorizationZ
  i := D.factorizationI
  p := D.factorizationP
  fac := D.factorization_fac
  hi := hi
  hp := hp

@[simp] lemma factorizationData_Z {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).Z = D.factorizationZ := rfl

@[simp] lemma factorizationData_i {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).i = D.factorizationI := rfl

@[simp] lemma factorizationData_p {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).p = D.factorizationP := rfl

/-- The second-factor endofunctor of this factorization is the normalized monad's functor. -/
lemma factorizationData_rFun {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).rFun = D.normalizedMonad.toFunctor := rfl

/-- Its point is the normalized monad unit. -/
lemma factorizationData_point {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.factorizationData hi hp).point = D.normalizedMonad.η := by
  ext f
  · rfl
  · exact (D.normalizedMonad_η_app_right f).symm

/-- The normalized monad as the exact raw input required by the accepted Prop4 construction. -/
@[expose] def rightMonad {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    MorphismProperty.AlgebraicWFS.Prop4.RightMonad (D.factorizationData hi hp) where
  μ := D.normalizedMonad.μ
  left_unit f := by
    simpa only [factorizationData_rFun, factorizationData_point, Functor.id_obj] using
      D.normalizedMonad.left_unit f
  right_unit f := by
    simpa only [factorizationData_rFun, factorizationData_point, Functor.id_obj] using
      D.normalizedMonad.right_unit f
  assoc := D.normalizedMonad.assoc

@[simp] lemma rightMonad_toMonad_toFunctor {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.rightMonad hi hp).toMonad.toFunctor = D.normalizedMonad.toFunctor := rfl

lemma rightMonad_toMonad_η {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.rightMonad hi hp).toMonad.η = D.normalizedMonad.η :=
  D.factorizationData_point hi hp

@[simp] lemma rightMonad_toMonad_η_app_right {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) (f : Arrow C) :
    ((D.rightMonad hi hp).toMonad.η.app f).right = 𝟙 f.right := rfl

/-- The raw Prop4 monad and the transported normalization are isomorphic as monads. -/
def rightMonadIsoNormalizedMonad {L R : MorphismProperty C}
    (hi : ∀ f : Arrow C, L (D.factorizationI.app f))
    (hp : ∀ f : Arrow C, R (D.factorizationP.app f)) :
    (D.rightMonad hi hp).toMonad ≅ D.normalizedMonad :=
  MonadIso.mk (Iso.refl _)
    (fun X => by
      change (D.factorizationData hi hp).point.app X ≫ 𝟙 _ = D.normalizedMonad.η.app X
      exact (Category.comp_id _).trans
        (NatTrans.congr_app (D.factorizationData_point hi hp) X))
    (fun X => by
      change D.normalizedMonad.μ.app X ≫ 𝟙 _ =
        ((D.normalizedMonad.map (𝟙 _) ≫ 𝟙 _)) ≫ D.normalizedMonad.μ.app X
      rw [Functor.map_id, Category.id_comp, Category.comp_id, Category.id_comp])

/-- A minimal membership choice used only to expose the raw Prop4 input. -/
@[expose] def topFactorizationData : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤ :=
  D.factorizationData (fun _ => by trivial) (fun _ => by trivial)

/-- The raw right monad associated to `topFactorizationData`. -/
@[expose] def topRightMonad : MorphismProperty.AlgebraicWFS.Prop4.RightMonad
    D.topFactorizationData :=
  D.rightMonad (fun _ => by trivial) (fun _ => by trivial)

/-- The raw top-class monad is strictly codomain-normalized on its unit. -/
@[simp] lemma topRightMonad_η_app_right (f : Arrow C) :
    (D.topRightMonad.toMonad.η.app f).right = 𝟙 f.right := rfl

/-- The top-class raw monad is isomorphic to the earlier normalization. -/
def topRightMonadIsoNormalizedMonad : D.topRightMonad.toMonad ≅ D.normalizedMonad :=
  D.rightMonadIsoNormalizedMonad _ _

end CategoryTheory.Monad.IdentityConnectedData
