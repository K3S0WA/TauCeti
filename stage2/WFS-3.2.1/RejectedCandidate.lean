/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Accessible weak factorization systems

A weak factorization system on a locally presentable category is accessible when it has a
functorial factorization whose middle-object functor is accessible. This is roadmap §3.2.1 and
GKR, Definition 2.4. The identity-left factorization shows that isomorphisms and all morphisms
form an accessible weak factorization system.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A weak factorization system on a locally presentable category is accessible when it has a
functorial factorization whose middle-object functor is accessible. (Roadmap §3.2.1; GKR,
Definition 2.4.) -/
def IsAccessibleWFS (L R : MorphismProperty C) : Prop :=
  IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
    ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}

namespace IsAccessibleWFS

variable {L R : MorphismProperty C}

/-- Introduction from the three defining conditions. -/
lemma of (hC : IsLocallyPresentable.{w} C) (hWFS : IsWeakFactorizationSystem L R)
    (h : ∃ F : FunctorialFactorizationData L R, F.Z.IsAccessible.{w}) :
    IsAccessibleWFS.{w} L R :=
  ⟨hC, hWFS, h⟩

/-- Introduction from an explicitly supplied accessible functorial factorization. -/
lemma of_factorizationData (hC : IsLocallyPresentable.{w} C)
    (hWFS : IsWeakFactorizationSystem L R) (F : FunctorialFactorizationData L R)
    (hF : F.Z.IsAccessible.{w}) : IsAccessibleWFS.{w} L R :=
  of hC hWFS ⟨F, hF⟩

/-- The underlying category is locally presentable. -/
lemma isLocallyPresentable (h : IsAccessibleWFS.{w} L R) : IsLocallyPresentable.{w} C :=
  h.1

/-- The underlying pair of morphism classes is a weak factorization system. -/
lemma isWeakFactorizationSystem (h : IsAccessibleWFS.{w} L R) :
    IsWeakFactorizationSystem L R :=
  h.2.1

/-- Elimination of the accessible functorial-factorization witness. -/
lemma exists_factorizationData (h : IsAccessibleWFS.{w} L R) :
    ∃ F : FunctorialFactorizationData L R, F.Z.IsAccessible.{w} :=
  h.2.2

/-- A chosen functorial factorization whose middle-object functor is accessible. -/
noncomputable def factorizationData (h : IsAccessibleWFS.{w} L R) :
    FunctorialFactorizationData L R :=
  h.exists_factorizationData.choose

/-- The middle-object functor of the chosen factorization is accessible. -/
lemma factorizationData_Z_isAccessible (h : IsAccessibleWFS.{w} L R) :
    h.factorizationData.Z.IsAccessible.{w} :=
  h.exists_factorizationData.choose_spec

/-- Ordinary factorization data extracted from the chosen accessible functorial factorization. -/
noncomputable def ordinaryFactorizationData (h : IsAccessibleWFS.{w} L R) :
    FactorizationData L R :=
  h.factorizationData.factorizationData

/-- The underlying factorization axiom, without retaining the accessible functorial witness. -/
lemma hasFactorization (h : IsAccessibleWFS.{w} L R) : HasFactorization L R :=
  h.isWeakFactorizationSystem.hasFactorization

end IsAccessibleWFS

/-- The identity-left functorial factorization `f = 𝟙 ≫ f`. Its middle-object functor is the
source projection `Arrow.leftFunc`. -/
@[expose]
def identityLeftFactorizationData :
    FunctorialFactorizationData (isomorphisms C) ⊤ where
  Z := Arrow.leftFunc
  i := 𝟙 Arrow.leftFunc
  p := Arrow.leftToRight
  fac := by simp
  hi _ := isomorphisms.infer_property _
  hp _ := trivial

/-- Isomorphisms and all morphisms form a weak factorization system, realized by the
identity-left factorization. -/
lemma isWeakFactorizationSystem_isomorphisms_top :
    IsWeakFactorizationSystem (isomorphisms C) ⊤ := by
  let _ : HasFactorization (isomorphisms C) ⊤ :=
    ⟨fun f ↦ ⟨(identityLeftFactorizationData.factorizationData f)⟩⟩
  let _ : (⊤ : MorphismProperty C).IsStableUnderRetracts :=
    { of_retract := fun _ _ ↦ trivial }
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi _hp
  let _ : IsIso i := hi
  infer_instance

/-- On a locally presentable category, isomorphisms and all morphisms form an accessible weak
factorization system. Accessibility concerns `Arrow.leftFunc`, the actual middle-object functor
of `identityLeftFactorizationData`. -/
lemma isAccessibleWFS_isomorphisms_top [IsLocallyPresentable.{w} C] :
    IsAccessibleWFS.{w} (isomorphisms C) ⊤ :=
  .of_factorizationData inferInstance isWeakFactorizationSystem_isomorphisms_top
    identityLeftFactorizationData
    (inferInstanceAs (Arrow.leftFunc : Arrow C ⥤ C).IsAccessible.{w})

/-- The middle object of the identity-left factorization is the source of the original arrow. -/
@[simp]
lemma identityLeftFactorizationData_Z_obj (f : Arrow C) :
    (identityLeftFactorizationData (C := C)).Z.obj f = f.left := rfl

/-- The first factor of the identity-left factorization is the identity on the source. -/
@[simp]
lemma identityLeftFactorizationData_i_app (f : Arrow C) :
    (identityLeftFactorizationData (C := C)).i.app f = 𝟙 f.left := rfl

/-- The second factor of the identity-left factorization is the original morphism. -/
@[simp]
lemma identityLeftFactorizationData_p_app (f : Arrow C) :
    (identityLeftFactorizationData (C := C)).p.app f = f.hom := rfl

end CategoryTheory.MorphismProperty
