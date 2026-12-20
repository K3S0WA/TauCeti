/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CoproductSaturation

/-!
# Ordinary-import checks for coproduct saturation

Verifier-only consumers, using the actual module under its intended generic premises and testing
its allowed logical axioms. No declaration from the candidate is duplicated or registered again.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CoproductSaturationNewPinChecks

variable {C : Type u} [Category.{v} C]
variable (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
  [MorphismProperty.IsStableUnderTransfiniteComposition.{w} K] [HasCoproducts.{w} C]

lemma generic_instance : MorphismProperty.IsStableUnderCoproducts.{w} K := inferInstance

lemma explicit_named_use : MorphismProperty.IsStableUnderCoproducts.{w} K :=
  MorphismProperty.isStableUnderCoproducts_of_isStableUnderTransfiniteComposition K

#print axioms CategoryTheory.MorphismProperty.colimMap_mem_of_isIso_of_ne
#print axioms CategoryTheory.MorphismProperty.isStableUnderCoproducts_of_isStableUnderTransfiniteComposition

end CoproductSaturationNewPinChecks
