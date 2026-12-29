/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Brown
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant

/-!
# Right derived functors of right Quillen functors

A right Quillen functor composed with a localization of its target has a right derived functor.
Such a right derived functor is characterized by its unit being invertible on fibrant objects, and
it remains right derived after arbitrary postcomposition. Brown's lemma for fibrant objects
supplies the derivability input in each case; the general derivability-structure API supplies the
existence, characterization, and postcomposition arguments. For `G : D ⥤ C` and `LC : C ⥤ HC`,
the common Brown input is `h : (FibrantObject.localizerMorphism D).Derives (G ⋙ LC)`, obtained
from `IsRightQuillen.map_weakEquivalence_of_fibration`. In the last two results, the second
localization enters via the unit `β : G ⋙ LC ⟶ LD ⋙ RG`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.3 and Corollary
  2.3.4.
-/

public section

open CategoryTheory
open CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v v' v'' v''' v₄ u u' u'' u''' u₄

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- The common Brown derivability input for a right Quillen functor `G : D ⥤ C` followed by a
localization `LC : C ⥤ HC`. If `f` is a fibration and weak equivalence between fibrant objects of
`D`, then `G.map f` is a weak equivalence: right Quillen preservation makes it a trivial fibration,
and `FibrantObject.localizerMorphism_derives_comp` turns this restricted preservation into
`(FibrantObject.localizerMorphism D).Derives (G ⋙ LC)`. -/
private lemma fibrantObject_derives_comp_of_isRightQuillen
    (G : D ⥤ C) [IsRightQuillen G]
    {HC : Type u''} [Category.{v''} HC] (LC : C ⥤ HC)
    [LC.IsLocalization (weakEquivalences C)] :
    (FibrantObject.localizerMorphism D).Derives (G ⋙ LC) :=
  FibrantObject.localizerMorphism_derives_comp G (weakEquivalences C) LC
    (fun {_ _} f _ _ hf hw ↦ by
      let _ : Fibration f := hf
      let _ : WeakEquivalence f := hw
      exact (weakEquivalence_iff _).1
        (IsRightQuillen.map_weakEquivalence_of_fibration G f))

/-- A right Quillen functor composed with a localization of its target has a right derived
functor with respect to the weak equivalences of its source. Brown's lemma derives the composite
on fibrant objects; pointwise right derived existence then gives total right derived existence. -/
theorem hasRightDerivedFunctor_of_isRightQuillen (G : D ⥤ C) [IsRightQuillen G]
    {HC : Type u''} [Category.{v''} HC] (LC : C ⥤ HC)
    [LC.IsLocalization (weakEquivalences C)] :
    (G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D) := by
  let h := fibrantObject_derives_comp_of_isRightQuillen G LC
  have := h.hasPointwiseRightDerivedFunctor
  exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- Let `G` be right Quillen, let `LD` and `LC` localize the weak equivalences of its source and
target, and let `β : G ⋙ LC ⟶ LD ⋙ RG`.
Then `(RG, β)` is a right derived functor of `G ⋙ LC` exactly when `β.app X` is an
isomorphism for every fibrant `X : D`. -/
theorem isRightDerivedFunctor_iff_isIso_app_of_isFibrant
    (G : D ⥤ C) [IsRightQuillen G]
    {HD : Type u''} [Category.{v''} HD] {HC : Type u'''} [Category.{v'''} HC]
    (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
    (RG : HD ⥤ HC) (β : G ⋙ LC ⟶ LD ⋙ RG) :
    RG.IsRightDerivedFunctor β (weakEquivalences D) ↔
      ∀ X : D, IsFibrant X → IsIso (β.app X) := by
  let h := fibrantObject_derives_comp_of_isRightQuillen G LC
  constructor
  · intro hRG X hX
    -- Install the proposition-valued derived and fibrancy hypotheses for the generic instance API.
    let _ : RG.IsRightDerivedFunctor β (weakEquivalences D) := hRG
    let _ : IsFibrant X := hX
    exact h.isIso_of_isRightDerivedFunctor β (FibrantObject.mk X)
  · intro hβ
    refine h.isRightDerivedFunctor_of_isIso β (fun X ↦ ?_)
    exact hβ X.obj X.property

/-- The right derived functor of a right Quillen functor is absolute under postcomposition.
With the unit `β : G ⋙ LC ⟶ LD ⋙ RG`, the unit after postcomposing with `H` is
`Functor.whiskerRight β H ≫ (Functor.associator LD RG H).hom`, in that order. -/
theorem isRightDerivedFunctor_comp_of_isRightQuillen
    (G : D ⥤ C) [IsRightQuillen G]
    {HD : Type u''} [Category.{v''} HD] {HC : Type u'''} [Category.{v'''} HC]
    (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]
    (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
    (RG : HD ⥤ HC) (β : G ⋙ LC ⟶ LD ⋙ RG)
    [RG.IsRightDerivedFunctor β (weakEquivalences D)]
    {E : Type u₄} [Category.{v₄} E] (H : HC ⥤ E) :
    (RG ⋙ H).IsRightDerivedFunctor
      (Functor.whiskerRight β H ≫ (Functor.associator LD RG H).hom)
      (weakEquivalences D) := by
  let h := fibrantObject_derives_comp_of_isRightQuillen G LC
  exact h.isRightDerivedFunctor_comp β H

end HomotopicalAlgebra
