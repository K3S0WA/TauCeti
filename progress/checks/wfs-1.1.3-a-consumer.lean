module

public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

public section

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory.MorphismProperty

open CategoryTheory Category

variable {C : Type u} [Category.{v} C]
variable {D : Type u₁} [Category.{v₁} D]
variable {E : Type u₂} [Category.{v₂} E]

example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem R.op L.op :=
  isWeakFactorizationSystem_op L R

example (L R : MorphismProperty C) (X : C) [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (L.over (X := X)) (R.over (X := X)) :=
  isWeakFactorizationSystem_over L R X

example (L R : MorphismProperty C) (X : C) [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (L.under (X := X)) (R.under (X := X)) :=
  isWeakFactorizationSystem_under L R X

example (L₁ R₁ : MorphismProperty C) (L₂ R₂ : MorphismProperty D)
    [IsWeakFactorizationSystem L₁ R₁] [IsWeakFactorizationSystem L₂ R₂] :
    IsWeakFactorizationSystem (L₁.prod L₂) (R₁.prod R₂) :=
  isWeakFactorizationSystem_prod L₁ R₁ L₂ R₂

example {L R : MorphismProperty C} (data : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] :
    L = data.leftMaps.retracts ∧ R = data.rightMaps.retracts :=
  ⟨data.left_eq_retracts_leftMaps, data.right_eq_retracts_rightMaps⟩

example (data : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤)
    {L R L' R' : MorphismProperty C}
    [IsWeakFactorizationSystem L R] [IsWeakFactorizationSystem L' R']
    (h : data.Realizes L R) (h' : data.Realizes L' R') : L = L' ∧ R = R' :=
  data.realizes_unique h h'

/-- The induced over-category factorization computes to the underlying factorization. -/
example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    (X : C) {A B : CategoryTheory.Over X} (f : A ⟶ B) :
    ∃ (Z : CategoryTheory.Over X) (i : A ⟶ Z) (p : Z ⟶ B),
      L i.left ∧ R p.left ∧ i.left ≫ p.left = f.left := by
  have := isWeakFactorizationSystem_over L R X
  let h := factorizationData (L.over (X := X)) (R.over (X := X)) f
  exact ⟨h.Z, h.i, h.p, h.hi, h.hp,
    congrArg (fun k : A ⟶ B => k.left) h.fac⟩

/-- The induced under-category lifting property gives an underlying diagonal with both
triangle equations. -/
example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    {Z : C} {A B X Y : CategoryTheory.Under Z} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : L i.right) (hp : R p.right) {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f i p g) :
    ∃ l : B.right ⟶ X.right, i.right ≫ l = f.right ∧ l ≫ p.right = g.right := by
  have := hasLiftingProperty_under L R i p hi hp
  have : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  refine ⟨sq.lift.right, ?_, ?_⟩
  · exact congrArg (fun k : A ⟶ X => k.right) sq.fac_left
  · exact congrArg (fun k : B ⟶ Y => k.right) sq.fac_right

/-- Product factorizations have the expected componentwise factorization equations. -/
example (L₁ R₁ : MorphismProperty C) (L₂ R₂ : MorphismProperty D)
    [IsWeakFactorizationSystem L₁ R₁] [IsWeakFactorizationSystem L₂ R₂]
    {A B : C × D} (f : A ⟶ B) :
    ∃ (Z : C × D) (i : A ⟶ Z) (p : Z ⟶ B),
      (L₁.prod L₂) i ∧ (R₁.prod R₂) p ∧
        i.1 ≫ p.1 = f.1 ∧ i.2 ≫ p.2 = f.2 := by
  have := isWeakFactorizationSystem_prod L₁ R₁ L₂ R₂
  let h := factorizationData (L₁.prod L₂) (R₁.prod R₂) f
  exact ⟨h.Z, h.i, h.p, h.hi, h.hp,
    congrArg _root_.Prod.fst h.fac, congrArg _root_.Prod.snd h.fac⟩

/-- Every class member has an explicit retract presentation by a left factorization map. -/
example {L R : MorphismProperty C} (data : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] {X Y : C} (f : X ⟶ Y) (hf : L f) :
    ∃ (Z W : C) (g : Z ⟶ W) (_ : RetractArrow f g), data.leftMaps g := by
  rw [data.left_eq_retracts_leftMaps] at hf
  exact hf

/-- The same holds on the right. -/
example {L R : MorphismProperty C} (data : FunctorialFactorizationData L R)
    [IsWeakFactorizationSystem L R] {X Y : C} (f : X ⟶ Y) (hf : R f) :
    ∃ (Z W : C) (g : Z ⟶ W) (_ : RetractArrow f g), data.rightMaps g := by
  rw [data.right_eq_retracts_rightMaps] at hf
  exact hf

end CategoryTheory.MorphismProperty
