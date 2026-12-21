/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor

/-!
# Derivability structures on bifibrant objects

We show that the inclusion of bifibrant objects into cofibrant objects is a right
derivability structure, and that the inclusion of bifibrant objects into fibrant objects
is a left derivability structure. The resolutions are obtained from the model-category
factorization axioms, and the categories of resolutions are connected by the lifting
properties of trivial cofibrations and trivial fibrations.
-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra.BifibrantObject

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

instance {X : CofibrantObject C}
    (R : (ιCofibrantObjectLocalizerMorphism C).RightResolution X) :
    WeakEquivalence R.w := by
  simpa only [weakEquivalence_iff] using R.hw

instance (X : CofibrantObject C) :
    IsConnected ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := by
  let R₀ : (ιCofibrantObjectLocalizerMorphism C).RightResolution X :=
    { X₁ := CofibrantObject.bifibrantResolutionObj X
      w := CofibrantObject.iBifibrantResolutionObj X
      hw := (CofibrantObject.instWeakEquivalenceIBifibrantResolutionObj X).mem }
  have hR₀ (R) : Nonempty (Zigzag R R₀) := by
    have sq : CommSq R.w.hom (CofibrantObject.iBifibrantResolutionObj X).hom
        (terminal.from _) (terminal.from _) := ⟨by simp⟩
    let _ : sq.HasLift := (ModelCategory.cm4a
      (CofibrantObject.iBifibrantResolutionObj X).hom (terminal.from R.X₁.obj)).sq_hasLift sq
    exact ⟨Zigzag.of_inv
      { f := homMk sq.lift
        comm := by ext; exact sq.fac_left }⟩
  have : Nonempty ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := ⟨R₀⟩
  exact zigzag_isConnected (fun R₁ R₂ ↦ (hR₀ R₁).some.trans (hR₀ R₂).some.symm)

instance : (ιCofibrantObjectLocalizerMorphism C).arrow.HasRightResolutions :=
  fun f ↦ ⟨{
    X₁ := Arrow.mk (CofibrantObject.bifibrantResolutionMap f.hom)
    w := Arrow.homMk (CofibrantObject.iBifibrantResolutionObj f.left)
      (CofibrantObject.iBifibrantResolutionObj f.right)
      (CofibrantObject.bifibrantResolutionMap_fac f.hom)
    hw := ⟨(CofibrantObject.instWeakEquivalenceIBifibrantResolutionObj f.left).mem,
      (CofibrantObject.instWeakEquivalenceIBifibrantResolutionObj f.right).mem⟩ }⟩

instance : (ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure := .mk' _

instance {X : FibrantObject C}
    (R : (ιFibrantObjectLocalizerMorphism C).LeftResolution X) :
    WeakEquivalence R.w := by
  simpa only [weakEquivalence_iff] using R.hw

instance (X : FibrantObject C) :
    WeakEquivalence (FibrantObject.homMk
      (CofibrantObject.HoCat.pResolutionObj X.obj)) := by
  rw [FibrantObject.weakEquivalence_homMk_iff]
  infer_instance

instance (X : FibrantObject C) :
    IsConnected ((ιFibrantObjectLocalizerMorphism C).LeftResolution X) := by
  let R₀ : (ιFibrantObjectLocalizerMorphism C).LeftResolution X :=
    { X₁ := mk (CofibrantObject.HoCat.resolutionObj X.obj)
      w := FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj X.obj)
      hw := (show WeakEquivalence (FibrantObject.homMk
        (CofibrantObject.HoCat.pResolutionObj X.obj)) from inferInstance).mem }
  have hR₀ (R) : Nonempty (Zigzag R R₀) := by
    have sq : CommSq (initial.to _) (initial.to _)
        (CofibrantObject.HoCat.pResolutionObj X.obj) R.w.hom := ⟨by simp⟩
    let _ : sq.HasLift := (ModelCategory.cm4b (initial.to R.X₁.obj)
      (CofibrantObject.HoCat.pResolutionObj X.obj)).sq_hasLift sq
    exact ⟨Zigzag.of_hom
      { f := homMk sq.lift
        comm := by ext; exact sq.fac_right }⟩
  have : Nonempty ((ιFibrantObjectLocalizerMorphism C).LeftResolution X) := ⟨R₀⟩
  exact zigzag_isConnected (fun R₁ R₂ ↦ (hR₀ R₁).some.trans (hR₀ R₂).some.symm)

instance : (ιFibrantObjectLocalizerMorphism C).arrow.HasLeftResolutions :=
  fun f ↦ ⟨{
    X₁ := Arrow.mk (homMk (CofibrantObject.HoCat.resolutionMap f.hom.hom))
    w := Arrow.homMk
      (FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj f.left.obj))
      (FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj f.right.obj))
      (by ext; exact (CofibrantObject.HoCat.resolutionMap_fac f.hom.hom).symm)
    hw := ⟨(show WeakEquivalence (FibrantObject.homMk
        (CofibrantObject.HoCat.pResolutionObj f.left.obj)) from inferInstance).mem,
      (show WeakEquivalence (FibrantObject.homMk
        (CofibrantObject.HoCat.pResolutionObj f.right.obj)) from inferInstance).mem⟩ }⟩

instance : (ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure := .mk' _

end HomotopicalAlgebra.BifibrantObject
