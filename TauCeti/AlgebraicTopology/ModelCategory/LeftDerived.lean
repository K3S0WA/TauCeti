/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen

import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import TauCeti.AlgebraicTopology.ModelCategory.Brown
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Left derived functors of left Quillen functors

A left Quillen functor between model categories, followed by a localization at the weak
equivalences of its target, has a left derived functor. The cofibrant objects compute every such
left derived functor, and postcomposition by any functor preserves it. The restricted preservation
needed for Brown's lemma follows directly from preservation of trivial cofibrations by a left
Quillen functor.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.3 and
  Corollary 2.3.4.
-/

public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v v' v'' v''' v₄ u u' u'' u''' u₄

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- A left Quillen functor composed with a localization at its target's weak equivalences
preserves weak equivalences between cofibrant objects into the target localization. Its restricted
preservation hypothesis follows from preservation of trivial cofibrations. -/
private lemma derives_comp_of_isLeftQuillen (F : C ⥤ D) [IsLeftQuillen F]
    {H : Type u''} [Category.{v''} H] (L : D ⥤ H)
    [L.IsLocalization (weakEquivalences D)] :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L) :=
  CofibrantObject.localizerMorphism_derives_comp F (weakEquivalences D) L
    (fun {_ _} f _ _ hf hwe ↦ by
      let _ : Cofibration f := hf
      let _ : WeakEquivalence f := hwe
      exact (weakEquivalence_iff _).1
        (IsLeftQuillen.map_weakEquivalence_of_cofibration F f))

/-- Let `F : C ⥤ D` be a left Quillen functor between model categories and let `L : D ⥤ H`
localize the weak equivalences of `D`. Then `F ⋙ L` has a left derived functor with respect to
the weak equivalences of `C`.

Brown's cofibrant inclusion derives `F ⋙ L`: on a cofibration which is a weak equivalence,
`IsLeftQuillen.map_weakEquivalence_of_cofibration` gives the required weak equivalence in `D`. The
resulting pointwise existence theorem and the standard derived-functor existence construction
give the conclusion. -/
theorem hasLeftDerivedFunctor_of_isLeftQuillen (F : C ⥤ D) [IsLeftQuillen F]
    {H : Type u''} [Category.{v''} H] (L : D ⥤ H)
    [L.IsLocalization (weakEquivalences D)] :
    (F ⋙ L).HasLeftDerivedFunctor (weakEquivalences C) := by
  have h : (CofibrantObject.localizerMorphism C).Derives (F ⋙ L) :=
    derives_comp_of_isLeftQuillen F L
  let _ : (F ⋙ L).HasPointwiseLeftDerivedFunctor (weakEquivalences C) :=
    h.hasPointwiseLeftDerivedFunctor
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
    (F ⋙ L) (weakEquivalences C)

/-- Let `F : C ⥤ D` be a left Quillen functor, and let `LC` and `LD` localize the weak
equivalences of `C` and `D`. For `LF : HC ⥤ HD` and a counit
`α : LC ⋙ LF ⟶ F ⋙ LD`, the pair
`(LF, α)` is a left derived functor with respect to the weak equivalences of `C` if and only if
`α.app X` is an isomorphism for every cofibrant `X : C`.

The forward implication installs the given derived-functor proposition as an instance and applies
Brown's derives witness at `CofibrantObject.mk X`. Conversely, the same witness reduces the
criterion to the components at underlying objects of cofibrant-object wrappers. -/
theorem isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant
    (F : C ⥤ D) [IsLeftQuillen F]
    {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
    (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]
    (LF : HC ⥤ HD) (α : LC ⋙ LF ⟶ F ⋙ LD) :
    LF.IsLeftDerivedFunctor α (weakEquivalences C) ↔
      ∀ X : C, IsCofibrant X → IsIso (α.app X) := by
  have h : (CofibrantObject.localizerMorphism C).Derives (F ⋙ LD) :=
    derives_comp_of_isLeftQuillen F LD
  constructor
  · intro hLF
    let _ : LF.IsLeftDerivedFunctor α (weakEquivalences C) := hLF
    intro X hX
    let _ : IsCofibrant X := hX
    -- The localizer is the full-subcategory inclusion; evaluating at `mk X` gives `X`.
    change IsIso (α.app ((CofibrantObject.localizerMorphism C).functor.obj
      (CofibrantObject.mk X)))
    exact h.isIso' α (CofibrantObject.mk X)
  · intro hα
    apply h.isLeftDerivedFunctor_of_isIso α
    intro X
    -- The localizer's inclusion sends the cofibrant-object wrapper to its underlying object.
    change IsIso (α.app X.obj)
    exact hα X.obj X.property

/-- Let `F : C ⥤ D` be left Quillen, let `LC` and `LD` localize the weak equivalences of `C`
and `D`, and let `(LF, α)` be a left derived functor of `F ⋙ LD`, where
`α : LC ⋙ LF ⟶ F ⋙ LD`. For every `G : HD ⥤ E`, `LF ⋙ G` is a left derived functor of
`F ⋙ LD ⋙ G`, with counit
`(Functor.associator LC LF G).inv ≫ Functor.whiskerRight α G`, in that order.

The hypothesis `h` supplied to `LocalizerMorphism.Derives.isLeftDerivedFunctor_comp` is Brown's
cofibrant-inclusion derives witness for `F ⋙ LD`; its restricted trivial-cofibration input comes
from `IsLeftQuillen.map_weakEquivalence_of_cofibration`. -/
theorem isLeftDerivedFunctor_comp_of_isLeftQuillen
    (F : C ⥤ D) [IsLeftQuillen F]
    {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
    (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]
    (LF : HC ⥤ HD) (α : LC ⋙ LF ⟶ F ⋙ LD)
    [LF.IsLeftDerivedFunctor α (weakEquivalences C)]
    {E : Type u₄} [Category.{v₄} E] (G : HD ⥤ E) :
    (LF ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator LC LF G).inv ≫ Functor.whiskerRight α G) (weakEquivalences C) := by
  have h : (CofibrantObject.localizerMorphism C).Derives (F ⋙ LD) :=
    derives_comp_of_isLeftQuillen F LD
  exact h.isLeftDerivedFunctor_comp α G

/-- The identity functor, with its two preservation fields proved by simplification, is a concrete
left Quillen functor to which the existence theorem applies at the canonical localization. -/
example {C : Type u} [Category.{v} C] [ModelCategory C] :
    (𝟭 C ⋙ (weakEquivalences C).Q).HasLeftDerivedFunctor (weakEquivalences C) := by
  let _ : IsLeftQuillen (𝟭 C) :=
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }
  exact hasLeftDerivedFunctor_of_isLeftQuillen (𝟭 C) (weakEquivalences C).Q

end HomotopicalAlgebra
