/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective

/-!
# Consumers of projective model structures

The examples in this file check that the public API synthesizes all three model structures and that
the two characterization theorems can be applied using only ordinary public imports.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C] [ModelCategory C]

example : ModelCategory (Arrow C) := inferInstance
example : ModelCategory (WalkingSpan ⥤ C) := inferInstance
example : ModelCategory (CommutativeSquare C) := ModelCategory.square

example {f g : Arrow C} (φ : f ⟶ g) [Cofibration φ.left]
    [Cofibration (arrowLatchingMap φ)] : Cofibration φ :=
  (cofibration_arrow_iff φ).2 ⟨inferInstance, inferInstance⟩

example (S : WalkingSpan ⥤ C)
    [IsCofibrant (S.obj WalkingSpan.zero)] [IsCofibrant (S.obj WalkingSpan.left)]
    [IsCofibrant (S.obj WalkingSpan.right)]
    [Cofibration (S.map WalkingSpan.Hom.fst)] [Cofibration (S.map WalkingSpan.Hom.snd)] :
    IsCofibrant S :=
  (isCofibrant_span_iff S).2 ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    inferInstance, inferInstance⟩

end HomotopicalAlgebra.Projective
