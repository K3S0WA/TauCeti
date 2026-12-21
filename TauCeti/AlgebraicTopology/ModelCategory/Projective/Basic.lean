/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Square

/-!
# Projective model structures on arrows, spans and commutative squares

This module exposes the three projective model structures as scoped instances
and records their elementary characterizations. Use `open scoped
HomotopicalAlgebra.Projective` to make the instances available.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]

noncomputable section

/-- The projective model structure on arrows, as a scoped instance. -/
scoped instance arrowModelCategory [ModelCategory C] : ModelCategory (Arrow C) :=
  Arrow.modelCategory

/-- The projective model structure on spans, as a scoped instance. -/
scoped instance spanModelCategory [ModelCategory C] : ModelCategory (WalkingSpan ⥤ C) :=
  Span.modelCategory

/-- The direct projective model structure on commutative squares, as a scoped instance. -/
scoped instance squareModelCategory [ModelCategory C] :
    ModelCategory (_root_.CategoryTheory.Square C) :=
  Square.modelCategory

end

open scoped HomotopicalAlgebra.Projective

noncomputable section

section Consumers

variable [ModelCategory C]

example : ModelCategory (Arrow C) := inferInstance
example : ModelCategory (WalkingSpan ⥤ C) := inferInstance
example : ModelCategory (_root_.CategoryTheory.Square C) := inferInstance

example {A B : Arrow C} (f : A ⟶ B) (hf : Cofibration f.left)
    (hl : Cofibration (Arrow.latchingMap f)) : Cofibration f :=
  (Arrow.cofibration_iff f).2 ⟨hf, hl⟩

example (F : WalkingSpan ⥤ C) :
    IsCofibrant F ↔
      IsCofibrant (F.obj WalkingSpan.zero) ∧
      IsCofibrant (F.obj WalkingSpan.left) ∧
      IsCofibrant (F.obj WalkingSpan.right) ∧
      Cofibration (F.map WalkingSpan.Hom.fst) ∧
      Cofibration (F.map WalkingSpan.Hom.snd) :=
  Span.isCofibrant_iff F

end Consumers

end

end HomotopicalAlgebra.Projective
