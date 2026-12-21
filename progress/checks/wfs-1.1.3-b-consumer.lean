module

public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

public section

universe v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]
variable (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂]

example : IsWeakFactorizationSystem W₂.op W₁.op := inferInstance

example (X : C) :
    IsWeakFactorizationSystem (W₁.over (X := X)) (W₂.over (X := X)) := inferInstance

example (X : C) :
    IsWeakFactorizationSystem (W₁.under (X := X)) (W₂.under (X := X)) := inferInstance

example {D : Type u'} [Category.{v'} D] (V₁ V₂ : MorphismProperty D)
    [IsWeakFactorizationSystem V₁ V₂] :
    IsWeakFactorizationSystem (W₁.prod V₁) (W₂.prod V₂) := inferInstance

/-- The opposite WFS gives lifts for arbitrary morphisms in its two induced classes. -/
example {A B X Y : Cᵒᵖ} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : W₂.op i) (hp : W₁.op p) : HasLiftingProperty i p :=
  hasLiftingProperty_of_wfs i p hi hp

/-- The over WFS applies to arbitrary commutative squares through the induced classes. -/
example (S : C) {A B X Y : Over S} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : (W₁.over (X := S)) i) (hp : (W₂.over (X := S)) p) :
    HasLiftingProperty i p :=
  hasLiftingProperty_of_wfs i p hi hp

/-- The under WFS applies to arbitrary commutative squares through the induced classes. -/
example (S : C) {A B X Y : Under S} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : (W₁.under (X := S)) i) (hp : (W₂.under (X := S)) p) :
    HasLiftingProperty i p :=
  hasLiftingProperty_of_wfs i p hi hp

/-- The product WFS gives a lift from componentwise hypotheses on arbitrary product morphisms. -/
example {D : Type u'} [Category.{v'} D] (V₁ V₂ : MorphismProperty D)
    [IsWeakFactorizationSystem V₁ V₂] {A B X Y : C × D}
    (i : A ⟶ B) (p : X ⟶ Y) (hi : (W₁.prod V₁) i) (hp : (W₂.prod V₂) p) :
    HasLiftingProperty i p :=
  hasLiftingProperty_of_wfs i p hi hp

/-- The explicit transported factorization data is available to ordinary downstream code. -/
noncomputable example (S : C) {A B : Over S} (f : A ⟶ B) :
    MapFactorizationData (W₁.over (X := S)) (W₂.over (X := S)) f :=
  (factorizationData W₁ W₂ f.left).over

/-- The explicit componentwise factorization data uses two independent factorizations. -/
noncomputable example {D : Type u'} [Category.{v'} D]
    (V₁ V₂ : MorphismProperty D) [HasFactorization V₁ V₂]
    {A B : C × D} (f : A ⟶ B) :
    MapFactorizationData (W₁.prod V₁) (W₂.prod V₂) f :=
  (factorizationData W₁ W₂ f.1).prod (factorizationData V₁ V₂ f.2)

section Uniqueness

variable (data : FunctorialFactorizationData W₁ W₂)

example : W₁ = data.leftMaps.retracts := data.leftClass_eq_retracts

example : W₂ = data.rightMaps.retracts := data.rightClass_eq_retracts

example {V₁ V₂ : MorphismProperty C} [IsWeakFactorizationSystem V₁ V₂]
    (hi : ∀ f, V₁ (data.i.app f)) (hp : ∀ f, V₂ (data.p.app f)) :
    W₁ = V₁ ∧ W₂ = V₂ :=
  data.wfs_unique hi hp

/-- Membership in the left WFS class gives membership in the stated retract closure. -/
example {X Y : C} (f : X ⟶ Y) (hf : W₁ f) : data.leftMaps.retracts f := by
  rw [← data.leftClass_eq_retracts]
  exact hf

/-- Membership in the right WFS class gives membership in the stated retract closure. -/
example {X Y : C} (f : X ⟶ Y) (hf : W₂ f) : data.rightMaps.retracts f := by
  rw [← data.rightClass_eq_retracts]
  exact hf

example (f : CategoryTheory.Arrow C) : data.leftMaps (data.i.app f) := data.mem_leftMaps f

example (f : CategoryTheory.Arrow C) : data.rightMaps (data.p.app f) := data.mem_rightMaps f

end Uniqueness

end CategoryTheory.MorphismProperty
