/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Accessible categorical pullbacks

The inverse-pair inserter is packaged by a top-level `cardinalInd`. An explicit equivalence to
`CategoricalPullback` transports accessibility, componentwise presentability, and both projection
results.
-/

@[expose] public section

namespace CategoryTheory.Limits.CategoricalPullback

open CategoryTheory Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] uliftCategory

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

/-- The lifted two-component source used to define the inverse-pair inserter. -/
abbrev sourceLift (A : Type u₁) (C : Type u₃) :=
  Pi.finTwo (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A)
    (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C)

/-- The lifted two-component target used to define the inverse-pair inserter. -/
abbrev targetLift (B : Type u₂) :=
  Pi.finTwo (Pi.liftCat.{max v₂ v₂, max u₂ u₂} B)
    (Pi.liftCat.{max v₂ v₂, max u₂ u₂} B)

/-- The two components of `(a,c) ↦ (F a, G c)` on the lifted product. -/
def inversePairLeftComponents (F : A ⥤ B) (G : C ⥤ B) :
    ∀ i, (∀ j, sourceLift.{v₁, v₃, u₁, u₃} A C j) ⥤ targetLift.{v₂, u₂} B i := fun i => match i with
  | 0 => Pi.eval (sourceLift.{v₁, v₃, u₁, u₃} A C) 0 ⋙
    (Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} A).inverse ⋙ F ⋙
      (Pi.liftCatEquiv.{max v₂ v₂, max u₂ u₂} B).functor
  | 1 => Pi.eval (sourceLift.{v₁, v₃, u₁, u₃} A C) 1 ⋙
    (Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} C).inverse ⋙ G ⋙
      (Pi.liftCatEquiv.{max v₂ v₂, max u₂ u₂} B).functor

/-- The functor `(a,c) ↦ (F a, G c)` from `A × C` to `B × B`. -/
def inversePairLeft (F : A ⥤ B) (G : C ⥤ B) : A × C ⥤ B × B :=
  (Pi.prodEquivalence.{v₁, v₃, u₁, u₃} A C).inverse ⋙
    Functor.pi' (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G) ⋙
      (Pi.prodEquivalence.{v₂, v₂, u₂, u₂} B B).functor

/-- The functor `(a,c) ↦ (G c, F a)` from `A × C` to `B × B`. -/
def inversePairRight (F : A ⥤ B) (G : C ⥤ B) : A × C ⥤ B × B :=
  Prod.swap A C ⋙ inversePairLeft.{v₃, v₂, v₁, u₃, u₂, u₁} G F

@[simp] lemma inversePairLeft_obj_fst (F : A ⥤ B) (G : C ⥤ B) (X : A × C) :
    ((inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).obj X).1 = F.obj X.1 := rfl

@[simp] lemma inversePairLeft_obj_snd (F : A ⥤ B) (G : C ⥤ B) (X : A × C) :
    ((inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).obj X).2 = G.obj X.2 := rfl

@[simp] lemma inversePairRight_obj_fst (F : A ⥤ B) (G : C ⥤ B) (X : A × C) :
    ((inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).obj X).1 = G.obj X.2 := rfl

@[simp] lemma inversePairRight_obj_snd (F : A ⥤ B) (G : C ⥤ B) (X : A × C) :
    ((inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).obj X).2 = F.obj X.1 := rfl

@[simp] lemma inversePairLeft_map_fst {F : A ⥤ B} {G : C ⥤ B} {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).map f).1 = F.map f.1 := rfl

@[simp] lemma inversePairLeft_map_snd {F : A ⥤ B} {G : C ⥤ B} {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).map f).2 = G.map f.2 := rfl

@[simp] lemma inversePairRight_map_fst {F : A ⥤ B} {G : C ⥤ B} {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).map f).1 = G.map f.2 := rfl

@[simp] lemma inversePairRight_map_snd {F : A ⥤ B} {G : C ⥤ B} {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).map f).2 = F.map f.1 := rfl

private lemma preservesPresentableOfEquivalence {D : Type u₁} {E : Type u₂}
    [Category.{v₁} D] [Category.{v₂} E] (e : D ≌ E) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    e.functor.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    change IsCardinalPresentable (e.functor.obj X) κ
    infer_instance

/-- The forward inverse-pair functor is `κ`-accessible. -/
instance inversePairLeft_isCardinalAccessible (F : A ⥤ B) (G : C ⥤ B) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).IsCardinalAccessible κ := by
  let eA := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} A
  let eC := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} C
  let _ : IsCardinalAccessibleCategory (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A) κ :=
    eA.isCardinalAccessibleCategory κ
  let _ : IsCardinalAccessibleCategory (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C) κ :=
    eC.isCardinalAccessibleCategory κ
  let _ : ∀ i, IsCardinalAccessibleCategory (sourceLift.{v₁, v₃, u₁, u₃} A C i) κ :=
    fun i => match i with
    | 0 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A) κ)
    | 1 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C) κ)
  let _ : ∀ i,
      (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G i).IsCardinalAccessible κ := fun i =>
    match i with
    | 0 => by dsimp [inversePairLeftComponents]; infer_instance
    | 1 => by dsimp [inversePairLeftComponents]; infer_instance
  let _ := Functor.isCardinalAccessible_pi'
    (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G) κ
  dsimp [inversePairLeft]
  infer_instance

/-- The forward inverse-pair functor preserves ordinal-chain colimits. -/
instance inversePairLeft_preservesColimitsOfShape_ord (F : A ⥤ B) (G : C ⥤ B)
    (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType A]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G) := by
  let eA := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} A
  let eC := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} C
  let _ : HasColimitsOfShape lam.ord.ToType (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A) :=
    Adjunction.hasColimitsOfShape_of_equivalence eA.inverse
  let _ : HasColimitsOfShape lam.ord.ToType (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C) :=
    Adjunction.hasColimitsOfShape_of_equivalence eC.inverse
  let _ : ∀ i, HasColimitsOfShape lam.ord.ToType (sourceLift.{v₁, v₃, u₁, u₃} A C i) :=
    fun i => match i with
    | 0 => inferInstanceAs (HasColimitsOfShape lam.ord.ToType
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A))
    | 1 => inferInstanceAs (HasColimitsOfShape lam.ord.ToType
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C))
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType
      (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G i) :=
    fun i => match i with
    | 0 => by dsimp [inversePairLeftComponents]; infer_instance
    | 1 => by dsimp [inversePairLeftComponents]; infer_instance
  let _ := Functor.preservesColimitsOfShape_pi'
    (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G) lam.ord.ToType
  dsimp [inversePairLeft]
  infer_instance

/-- The two lifted forward components preserve `κ`-presentable objects. -/
theorem inversePairLeftComponents_preservesCardinalPresentable (F : A ⥤ B) (G : C ⥤ B)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory C κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] (i : Fin 2) :
    (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G i).PreservesCardinalPresentable κ := by
  have hI : HasCardinalLT (Fin 2) κ :=
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  let eA := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} A
  let eC := Pi.liftCatEquiv.{max v₁ v₃, max u₁ u₃} C
  let eB := Pi.liftCatEquiv.{max v₂ v₂, max u₂ u₂} B
  let _ : IsCardinalAccessibleCategory (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A) κ :=
    eA.isCardinalAccessibleCategory κ
  let _ : IsCardinalAccessibleCategory (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C) κ :=
    eC.isCardinalAccessibleCategory κ
  let _ : ∀ i, IsCardinalAccessibleCategory (sourceLift.{v₁, v₃, u₁, u₃} A C i) κ :=
    fun i => match i with
    | 0 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} A) κ)
    | 1 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₁ v₃, max u₁ u₃} C) κ)
  let _ := preservesPresentableOfEquivalence eA.symm κ
  let _ := preservesPresentableOfEquivalence eC.symm κ
  let _ := preservesPresentableOfEquivalence eB κ
  match i with
  | 0 =>
    let _ := Pi.eval_preservesCardinalPresentable hI (C := sourceLift.{v₁, v₃, u₁, u₃} A C) 0
    exact {
      le_inverseImage_isCardinalPresentable := by
        intro X hX
        change IsCardinalPresentable (eB.functor.obj (F.obj (eA.inverse.obj (X 0)))) κ
        have h₀ := (Pi.eval_preservesCardinalPresentable hI
          (C := sourceLift.{v₁, v₃, u₁, u₃} A C) 0).le_inverseImage_isCardinalPresentable X hX
        have h₁ := Functor.le_inverseImage_isCardinalPresentable eA.symm.functor κ _ h₀
        have h₂ := Functor.le_inverseImage_isCardinalPresentable F κ _ h₁
        exact Functor.le_inverseImage_isCardinalPresentable eB.functor κ _ h₂ }
  | 1 =>
    let _ := Pi.eval_preservesCardinalPresentable hI (C := sourceLift.{v₁, v₃, u₁, u₃} A C) 1
    exact {
      le_inverseImage_isCardinalPresentable := by
        intro X hX
        change IsCardinalPresentable (eB.functor.obj (G.obj (eC.inverse.obj (X 1)))) κ
        have h₀ := (Pi.eval_preservesCardinalPresentable hI
          (C := sourceLift.{v₁, v₃, u₁, u₃} A C) 1).le_inverseImage_isCardinalPresentable X hX
        have h₁ := Functor.le_inverseImage_isCardinalPresentable eC.symm.functor κ _ h₀
        have h₂ := Functor.le_inverseImage_isCardinalPresentable G κ _ h₁
        exact Functor.le_inverseImage_isCardinalPresentable eB.functor κ _ h₂ }

/-- The forward inverse-pair functor preserves `κ`-presentable objects. -/
instance inversePairLeft_preservesCardinalPresentable (F : A ⥤ B) (G : C ⥤ B)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory B κ] [IsCardinalAccessibleCategory C κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] :
    (inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G).PreservesCardinalPresentable κ := by
  have hI : HasCardinalLT (Fin 2) κ :=
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  let eB := Pi.liftCatEquiv.{max v₂ v₂, max u₂ u₂} B
  let _ : IsCardinalAccessibleCategory (Pi.liftCat.{max v₂ v₂, max u₂ u₂} B) κ :=
    eB.isCardinalAccessibleCategory κ
  let _ : ∀ i, IsCardinalAccessibleCategory (targetLift.{v₂, u₂} B i) κ := fun i => match i with
    | 0 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₂ v₂, max u₂ u₂} B) κ)
    | 1 => inferInstanceAs (IsCardinalAccessibleCategory
      (Pi.liftCat.{max v₂ v₂, max u₂ u₂} B) κ)
  let _ : ∀ i, (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F
      G i).PreservesCardinalPresentable κ :=
    inversePairLeftComponents_preservesCardinalPresentable F G κ
  let _ := Functor.preservesCardinalPresentable_pi'
    (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G) κ hI
  let _ := preservesPresentableOfEquivalence (Pi.prodEquivalence.{v₁, v₃, u₁, u₃} A C).symm κ
  let _ := preservesPresentableOfEquivalence (Pi.prodEquivalence.{v₂, v₂, u₂, u₂} B B) κ
  exact {
    le_inverseImage_isCardinalPresentable := by
      intro X hX
      change IsCardinalPresentable ((Pi.prodEquivalence.{v₂, v₂, u₂, u₂} B B).functor.obj
        ((Functor.pi' (inversePairLeftComponents.{v₁, v₂, v₃, u₁, u₂, u₃} F G)).obj
          ((Pi.prodEquivalence.{v₁, v₃, u₁, u₃} A C).inverse.obj X))) κ
      infer_instance }

/-- The backward inverse-pair functor is `κ`-accessible. -/
instance inversePairRight_isCardinalAccessible (F : A ⥤ B) (G : C ⥤ B) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).IsCardinalAccessible κ := by
  dsimp [inversePairRight]
  infer_instance

/-- The backward inverse-pair functor preserves ordinal-chain colimits. -/
instance inversePairRight_preservesColimitsOfShape_ord (F : A ⥤ B) (G : C ⥤ B)
    (lam : Cardinal.{w}) [HasColimitsOfShape lam.ord.ToType A]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G) := by
  dsimp [inversePairRight]
  infer_instance

/-- The backward inverse-pair functor preserves `κ`-presentable objects. -/
instance inversePairRight_preservesCardinalPresentable (F : A ⥤ B) (G : C ⥤ B)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory B κ] [IsCardinalAccessibleCategory C κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] :
    (inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G).PreservesCardinalPresentable κ := by
  let _ := preservesPresentableOfEquivalence (Prod.braiding A C) κ
  exact {
    le_inverseImage_isCardinalPresentable := by
      intro X hX
      change IsCardinalPresentable ((inversePairLeft.{v₃, v₂, v₁, u₃, u₂, u₁} G F).obj
        ((Prod.swap A C).obj X)) κ
      infer_instance }

/-- The inserter whose objects are `(a,c,θ' : F a ⟶ G c, θ'' : G c ⟶ F a)`. -/
abbrev InversePairInserter (F : A ⥤ B) (G : C ⥤ B) :=
  Inserter (inversePairLeft.{v₁, v₂, v₃, u₁, u₂, u₃} F G)
    (inversePairRight.{v₁, v₂, v₃, u₁, u₂, u₃} F G)

/-- The first component projection from the inverse-pair inserter. -/
def inserterFst (F : A ⥤ B) (G : C ⥤ B) : InversePairInserter F G ⥤ A :=
  Inserter.proj _ _ ⋙ Prod.fst A C

/-- The second component projection from the inverse-pair inserter. -/
def inserterSnd (F : A ⥤ B) (G : C ⥤ B) : InversePairInserter F G ⥤ C :=
  Inserter.proj _ _ ⋙ Prod.snd A C

/-- The functor sending an inverse-pair object to `F a`. -/
def sourceF (F : A ⥤ B) (G : C ⥤ B) : InversePairInserter F G ⥤ B :=
  inserterFst F G ⋙ F

/-- The functor sending an inverse-pair object to `G c`. -/
def sourceG (F : A ⥤ B) (G : C ⥤ B) : InversePairInserter F G ⥤ B :=
  inserterSnd F G ⋙ G

/-- The forward structure map `θ' : F a ⟶ G c`. -/
def inversePairForward (F : A ⥤ B) (G : C ⥤ B) : sourceF F G ⟶ sourceG F G where
  app X := X.hom.1
  naturality _ _ f := congrArg (fun g => g.1) (Inserter.comm f)

/-- The backward structure map `θ'' : G c ⟶ F a`. -/
def inversePairBackward (F : A ⥤ B) (G : C ⥤ B) : sourceG F G ⟶ sourceF F G where
  app X := X.hom.2
  naturality _ _ f := congrArg (fun g => g.2) (Inserter.comm f)

/-- The two source functors for the inverse equations. -/
def inversePairEquationSource (F : A ⥤ B) (G : C ⥤ B) :
    Fin 2 → InversePairInserter F G ⥤ B := fun i => match i with
  | 0 => sourceF F G
  | 1 => sourceG F G

/-- The two composites `θ' ≫ θ''` and `θ'' ≫ θ'`. -/
def inversePairEquationLeft (F : A ⥤ B) (G : C ⥤ B) : ∀ i, inversePairEquationSource F G i ⟶
    inversePairEquationSource F G i := fun i => match i with
  | 0 => inversePairForward F G ≫ inversePairBackward F G
  | 1 => inversePairBackward F G ≫ inversePairForward F G

/-- The two identity natural transformations compared with the inverse composites. -/
def inversePairEquationRight (F : A ⥤ B) (G : C ⥤ B) : ∀ i, inversePairEquationSource F G i ⟶
    inversePairEquationSource F G i := fun i => match i with
  | 0 => 𝟙 _
  | 1 => 𝟙 _

/-- The joint-equifier property imposing both inverse equations. -/
abbrev InversePairProperty (F : A ⥤ B) (G : C ⥤ B) : ObjectProperty (InversePairInserter F G) :=
  jointEquifier (inversePairEquationLeft F G) (inversePairEquationRight F G)

/-- Inverse pairs as a full subcategory of the inserter. -/
abbrev InversePair (F : A ⥤ B) (G : C ⥤ B) := (InversePairProperty F G).FullSubcategory

/-- Construct an inverse pair from an inserter object and both inverse equations. -/
def inversePairMk (F : A ⥤ B) (G : C ⥤ B) (E : InversePairInserter F G)
    (h₀ : E.hom.1 ≫ E.hom.2 = 𝟙 (F.obj E.obj.1))
    (h₁ : E.hom.2 ≫ E.hom.1 = 𝟙 (G.obj E.obj.2)) : InversePair F G where
  obj := E
  property := by
    apply mem_jointEquifier
    intro i
    match i with
    | 0 => exact h₀
    | 1 => exact h₁

/-- The first inverse equation `θ' ≫ θ'' = 𝟙`. -/
lemma inversePair_hom_inv_left (F : A ⥤ B) (G : C ⥤ B) (X : InversePair F G) :
    X.obj.hom.1 ≫ X.obj.hom.2 = 𝟙 (F.obj X.obj.obj.1) := by
  have h := app_eq_of_mem_jointEquifier X.property 0
  simpa [inversePairEquationLeft, inversePairEquationRight, inversePairEquationSource,
    inversePairForward, inversePairBackward, sourceF, sourceG, inserterFst, inserterSnd] using h

/-- The second inverse equation `θ'' ≫ θ' = 𝟙`. -/
lemma inversePair_hom_inv_right (F : A ⥤ B) (G : C ⥤ B) (X : InversePair F G) :
    X.obj.hom.2 ≫ X.obj.hom.1 = 𝟙 (G.obj X.obj.obj.2) := by
  have h := app_eq_of_mem_jointEquifier X.property 1
  simpa [inversePairEquationLeft, inversePairEquationRight, inversePairEquationSource,
    inversePairForward, inversePairBackward, sourceF, sourceG, inserterFst, inserterSnd] using h

section Accessibility

variable (F : A ⥤ B) (G : C ⥤ B) (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
  (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
  [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
  [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
  [HasColimitsOfShape lam.ord.ToType C] [PreservesColimitsOfShape lam.ord.ToType F]
  [PreservesColimitsOfShape lam.ord.ToType G]

include lam hlam₀ hlamκ in
/-- The inverse-pair inserter is `κ`-accessible. -/
theorem inversePairInserter_isCardinalAccessible :
    IsCardinalAccessibleCategory (InversePairInserter F G) κ :=
  Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- The `F`-source functor is `κ`-accessible. -/
instance sourceF_isCardinalAccessible : (sourceF F G).IsCardinalAccessible κ := by
  dsimp [sourceF, inserterFst]
  infer_instance

/-- The `G`-source functor is `κ`-accessible. -/
instance sourceG_isCardinalAccessible : (sourceG F G).IsCardinalAccessible κ := by
  dsimp [sourceG, inserterSnd]
  infer_instance

/-- The `F`-source functor preserves ordinal-chain colimits. -/
instance sourceF_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (sourceF F G) := by
  dsimp [sourceF, inserterFst]
  infer_instance

/-- The `G`-source functor preserves ordinal-chain colimits. -/
instance sourceG_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (sourceG F G) := by
  dsimp [sourceG, inserterSnd]
  infer_instance

include lam hlam₀ hlamκ in
/-- The `F`-source functor preserves `κ`-presentable objects. -/
theorem sourceF_preservesCardinalPresentable : (sourceF F G).PreservesCardinalPresentable κ := by
  let _ := Inserter.Accessible.proj_preservesCardinalPresentable
    (F := inversePairLeft F G) (G := inversePairRight F G) κ lam hlam₀ hlamκ
  dsimp [sourceF, inserterFst]
  infer_instance

include lam hlam₀ hlamκ in
/-- The `G`-source functor preserves `κ`-presentable objects. -/
theorem sourceG_preservesCardinalPresentable : (sourceG F G).PreservesCardinalPresentable κ := by
  let _ := Inserter.Accessible.proj_preservesCardinalPresentable
    (F := inversePairLeft F G) (G := inversePairRight F G) κ lam hlam₀ hlamκ
  dsimp [sourceG, inserterSnd]
  infer_instance

/-- Each equation source functor is `κ`-accessible. -/
instance inversePairEquationSource_isCardinalAccessible (i : Fin 2) :
    (inversePairEquationSource F G i).IsCardinalAccessible κ := by
  match i with
  | 0 => exact sourceF_isCardinalAccessible F G κ
  | 1 => exact sourceG_isCardinalAccessible F G κ

/-- Each equation source functor preserves ordinal-chain colimits. -/
instance inversePairEquationSource_preservesColimitsOfShape_ord (i : Fin 2) :
    PreservesColimitsOfShape lam.ord.ToType (inversePairEquationSource F G i) := by
  match i with
  | 0 => exact sourceF_preservesColimitsOfShape_ord F G lam
  | 1 => exact sourceG_preservesColimitsOfShape_ord F G lam

include lam hlam₀ hlamκ in
/-- Each equation source functor preserves `κ`-presentable objects. -/
theorem inversePairEquationSource_preservesCardinalPresentable (i : Fin 2) :
    (inversePairEquationSource F G i).PreservesCardinalPresentable κ := by
  match i with
  | 0 => exact sourceF_preservesCardinalPresentable F G κ lam hlam₀ hlamκ
  | 1 => exact sourceG_preservesCardinalPresentable F G κ lam hlam₀ hlamκ

include lam hlam₀ hlamκ in
/-- The inverse-pair property is generated by its ambiently presentable objects under
`κ`-filtered colimits. This is the independent top-level `cardinalInd` packaging. -/
theorem inversePairProperty_eq_cardinalInd :
    InversePairProperty F G =
      ((InversePairProperty F G) ⊓
        isCardinalPresentable (InversePairInserter F G) κ).cardinalInd κ := by
  have hI : HasCardinalLT (Fin 2) κ :=
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  let _ := inversePairInserter_isCardinalAccessible F G κ lam hlam₀ hlamκ
  let _ : ∀ i, (inversePairEquationSource F G i).PreservesCardinalPresentable κ := fun i =>
    match i with
    | 0 => sourceF_preservesCardinalPresentable F G κ lam hlam₀ hlamκ
    | 1 => sourceG_preservesCardinalPresentable F G κ lam hlam₀ hlamκ
  let _ : IsCardinalAccessibleCategory (∀ _ : Fin 2, B) κ := isCardinalAccessibleCategory_pi hI
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : Fin 2, B) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' (inversePairEquationSource F G) κ
  let _ := Functor.preservesCardinalPresentable_pi' (inversePairEquationSource F G) κ hI
  let _ := Functor.preservesColimitsOfShape_pi' (inversePairEquationSource F G) lam.ord.ToType
  rw [InversePairProperty, JointEquifierAccessible.jointEquifier_eq_equifier_pi']
  exact EquifierAccessible.equifier_eq_cardinalInd κ lam hlam₀ hlamκ _ _

include lam hlam₀ hlamκ in
/-- The inverse-pair full subcategory is `κ`-accessible. -/
theorem inversePair_isCardinalAccessible : IsCardinalAccessibleCategory (InversePair F G) κ := by
  let _ := inversePairInserter_isCardinalAccessible F G κ lam hlam₀ hlamκ
  change IsCardinalAccessibleCategory (InversePairProperty F G).FullSubcategory κ
  rw [inversePairProperty_eq_cardinalInd F G κ lam hlam₀ hlamκ]
  exact ObjectProperty.isCardinalAccessibleCategory_cardinalInd inf_le_right

include lam hlam₀ hlamκ in
/-- Presentability in the inverse-pair full subcategory is detected in the inserter. -/
theorem isCardinalPresentable_inversePair_iff (X : InversePair F G) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ := inversePairInserter_isCardinalAccessible F G κ lam hlam₀ hlamκ
  revert X
  change ∀ X : (InversePairProperty F G).FullSubcategory,
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ
  rw [inversePairProperty_eq_cardinalInd F G κ lam hlam₀ hlamκ]
  intro X
  exact ObjectProperty.isCardinalPresentable_cardinalInd_iff inf_le_right X

end Accessibility

/-- Forget the inverse equations and regard an inverse pair as a categorical-pullback triple. -/
def inversePairToPullback (F : A ⥤ B) (G : C ⥤ B) : InversePair F G ⥤ F ⊡ G where
  obj X := {
    fst := X.obj.obj.1
    snd := X.obj.obj.2
    iso := {
      hom := X.obj.hom.1
      inv := X.obj.hom.2
      hom_inv_id := inversePair_hom_inv_left F G X
      inv_hom_id := inversePair_hom_inv_right F G X } }
  map f := {
    fst := f.hom.hom.1
    snd := f.hom.hom.2
    w := congrArg (fun g => g.1) (Inserter.comm f.hom) }

/-- Expand a categorical-pullback isomorphism into an inverse pair. -/
def pullbackToInversePair (F : A ⥤ B) (G : C ⥤ B) : F ⊡ G ⥤ InversePair F G where
  obj X := inversePairMk F G {
    obj := (X.fst, X.snd)
    hom := (X.iso.hom, X.iso.inv) } X.iso.hom_inv_id X.iso.inv_hom_id
  map f := ObjectProperty.homMk {
    hom := (f.fst, f.snd)
    comm := by
      apply Prod.ext
      · exact f.w
      · exact f.w' }
  map_id := by
    intro X
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl
  map_comp := by
    intro X Y Z f g
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl

/-- The comparison from inverse pairs to categorical pullbacks is full. -/
instance inversePairToPullback_full (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairToPullback F G).Full where
  map_surjective {X Y} f := ⟨ObjectProperty.homMk {
    hom := (f.fst, f.snd)
    comm := by
      apply Prod.ext
      · exact f.w
      · exact f.w' }, by apply CategoricalPullback.hom_ext <;> rfl⟩

/-- The comparison from inverse pairs to categorical pullbacks is faithful. -/
instance inversePairToPullback_faithful (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairToPullback F G).Faithful where
  map_injective {X Y} f g h := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    apply Prod.ext
    · exact congrArg (fun k => k.fst) h
    · exact congrArg (fun k => k.snd) h

/-- Every categorical-pullback triple is an inverse-pair image up to isomorphism. -/
instance inversePairToPullback_essSurj (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairToPullback F G).EssSurj where
  mem_essImage X := ⟨(pullbackToInversePair F G).obj X,
    ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
      (by simp [pullbackToInversePair, inversePairToPullback, inversePairMk])⟩⟩

/-- The comparison from inverse pairs to categorical pullbacks is an equivalence. -/
instance inversePairToPullback_isEquivalence (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairToPullback F G).IsEquivalence where

/-- The inverse-pair full subcategory is equivalent to the categorical pullback. -/
noncomputable def inversePairEquivalence (F : A ⥤ B) (G : C ⥤ B) :
    InversePair F G ≌ F ⊡ G :=
  (inversePairToPullback F G).asEquivalence

@[simp] lemma inversePairToPullback_obj_iso_hom (F : A ⥤ B) (G : C ⥤ B)
    (X : InversePair F G) : ((inversePairToPullback F G).obj X).iso.hom = X.obj.hom.1 := rfl

@[simp] lemma inversePairToPullback_obj_iso_inv (F : A ⥤ B) (G : C ⥤ B)
    (X : InversePair F G) : ((inversePairToPullback F G).obj X).iso.inv = X.obj.hom.2 := rfl

@[simp] lemma pullbackToInversePair_obj_hom_fst (F : A ⥤ B) (G : C ⥤ B) (X : F ⊡ G) :
    ((pullbackToInversePair F G).obj X).obj.hom.1 = X.iso.hom := rfl

@[simp] lemma pullbackToInversePair_obj_hom_snd (F : A ⥤ B) (G : C ⥤ B) (X : F ⊡ G) :
    ((pullbackToInversePair F G).obj X).obj.hom.2 = X.iso.inv := rfl

/-- The forward equivalence is strictly compatible with the first projection. -/
noncomputable def inversePairEquivalenceFunctorCompπ₁ (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairEquivalence F G).functor ⋙ π₁ F G ≅
      (InversePairProperty F G).ι ⋙ inserterFst F G :=
  NatIso.ofComponents
    (fun X => Iso.refl (((inversePairEquivalence F G).functor ⋙ π₁ F G).obj X))
    (fun f => by
      change f.hom.hom.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.1
      simp)

/-- The forward equivalence is strictly compatible with the second projection. -/
noncomputable def inversePairEquivalenceFunctorCompπ₂ (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairEquivalence F G).functor ⋙ π₂ F G ≅
      (InversePairProperty F G).ι ⋙ inserterSnd F G :=
  NatIso.ofComponents
    (fun X => Iso.refl (((inversePairEquivalence F G).functor ⋙ π₂ F G).obj X))
    (fun f => by
      change f.hom.hom.2 ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.2
      simp)

/-- The first projection from inverse pairs. -/
def inversePairFst (F : A ⥤ B) (G : C ⥤ B) : InversePair F G ⥤ A :=
  (InversePairProperty F G).ι ⋙ inserterFst F G

/-- The second projection from inverse pairs. -/
def inversePairSnd (F : A ⥤ B) (G : C ⥤ B) : InversePair F G ⥤ C :=
  (InversePairProperty F G).ι ⋙ inserterSnd F G

/-- The first inverse-pair projection after the inverse equivalence is `π₁`. -/
noncomputable def π₁TransportIso (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairEquivalence F G).inverse ⋙ inversePairFst F G ≅ π₁ F G :=
  Functor.isoWhiskerLeft (inversePairEquivalence F G).inverse
      (inversePairEquivalenceFunctorCompπ₁ F G).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inversePairEquivalence F G).counitIso (π₁ F G) ≪≫
        Functor.leftUnitor _

/-- The second inverse-pair projection after the inverse equivalence is `π₂`. -/
noncomputable def π₂TransportIso (F : A ⥤ B) (G : C ⥤ B) :
    (inversePairEquivalence F G).inverse ⋙ inversePairSnd F G ≅ π₂ F G :=
  Functor.isoWhiskerLeft (inversePairEquivalence F G).inverse
      (inversePairEquivalenceFunctorCompπ₂ F G).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inversePairEquivalence F G).counitIso (π₂ F G) ≪≫
        Functor.leftUnitor _

section PullbackAccessibility

variable (F : A ⥤ B) (G : C ⥤ B) (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
  (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
  [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
  [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
  [HasColimitsOfShape lam.ord.ToType C] [PreservesColimitsOfShape lam.ord.ToType F]
  [PreservesColimitsOfShape lam.ord.ToType G]

include lam hlam₀ hlamκ in
/-- The first inverse-pair projection is `κ`-accessible. -/
theorem inversePairFst_isCardinalAccessible : (inversePairFst F G).IsCardinalAccessible κ := by
  let _ := inversePairInserter_isCardinalAccessible F G κ lam hlam₀ hlamκ
  dsimp [inversePairFst, inserterFst]
  infer_instance

include lam hlam₀ hlamκ in
/-- The second inverse-pair projection is `κ`-accessible. -/
theorem inversePairSnd_isCardinalAccessible : (inversePairSnd F G).IsCardinalAccessible κ := by
  let _ := inversePairInserter_isCardinalAccessible F G κ lam hlam₀ hlamκ
  dsimp [inversePairSnd, inserterSnd]
  infer_instance

/-- The first inverse-pair projection preserves ordinal-chain colimits. -/
instance inversePairFst_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (inversePairFst F G) := by
  dsimp [inversePairFst, inserterFst]
  infer_instance

/-- The second inverse-pair projection preserves ordinal-chain colimits. -/
instance inversePairSnd_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (inversePairSnd F G) := by
  dsimp [inversePairSnd, inserterSnd]
  infer_instance

include lam hlam₀ hlamκ in
/-- The categorical pullback of `κ`-accessible functors is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_categoricalPullback :
    IsCardinalAccessibleCategory (F ⊡ G) κ := by
  let _ := inversePair_isCardinalAccessible F G κ lam hlam₀ hlamκ
  exact (inversePairEquivalence F G).isCardinalAccessibleCategory κ

include lam hlam₀ hlamκ in
/-- Presentability in a categorical pullback is detected by both components. -/
theorem isCardinalPresentable_categoricalPullback_iff (X : F ⊡ G) :
    IsCardinalPresentable X κ ↔
      IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ := by
  let e := inversePairEquivalence F G
  rw [← isCardinalPresentable_iff_of_isEquivalence X κ e.inverse]
  rw [isCardinalPresentable_inversePair_iff F G κ lam hlam₀ hlamκ]
  rw [Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ]
  rw [isCardinalPresentable_prod_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    change IsCardinalPresentable ((π₁ F G).obj ((e.inverse ⋙ e.functor).obj X)) κ at h₁
    change IsCardinalPresentable ((π₂ F G).obj ((e.inverse ⋙ e.functor).obj X)) κ at h₂
    let _ := h₁
    let _ := h₂
    exact ⟨isCardinalPresentable_of_iso ((π₁ F G).mapIso (e.counitIso.app X)) κ,
      isCardinalPresentable_of_iso ((π₂ F G).mapIso (e.counitIso.app X)) κ⟩
  · rintro ⟨h₁, h₂⟩
    change IsCardinalPresentable ((π₁ F G).obj ((𝟭 F ⊡ G).obj X)) κ at h₁
    change IsCardinalPresentable ((π₂ F G).obj ((𝟭 F ⊡ G).obj X)) κ at h₂
    let _ := h₁
    let _ := h₂
    exact ⟨isCardinalPresentable_of_iso ((π₁ F G).mapIso (e.counitIso.app X)).symm κ,
      isCardinalPresentable_of_iso ((π₂ F G).mapIso (e.counitIso.app X)).symm κ⟩

include lam hlam₀ hlamκ in
/-- The first categorical-pullback projection is `κ`-accessible. -/
theorem π₁_isCardinalAccessible : (π₁ F G).IsCardinalAccessible κ := by
  let _ := inversePairFst_isCardinalAccessible F G κ lam hlam₀ hlamκ
  exact Functor.isCardinalAccessible_of_natIso (π₁TransportIso F G) κ

include lam hlam₀ hlamκ in
/-- The second categorical-pullback projection is `κ`-accessible. -/
theorem π₂_isCardinalAccessible : (π₂ F G).IsCardinalAccessible κ := by
  let _ := inversePairSnd_isCardinalAccessible F G κ lam hlam₀ hlamκ
  exact Functor.isCardinalAccessible_of_natIso (π₂TransportIso F G) κ

/-- The first categorical-pullback projection preserves ordinal-chain colimits. -/
instance π₁_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (π₁ F G) :=
  preservesColimitsOfShape_of_natIso (π₁TransportIso F G)

/-- The second categorical-pullback projection preserves ordinal-chain colimits. -/
instance π₂_preservesColimitsOfShape_ord :
    PreservesColimitsOfShape lam.ord.ToType (π₂ F G) :=
  preservesColimitsOfShape_of_natIso (π₂TransportIso F G)

include lam hlam₀ hlamκ in
/-- The first categorical-pullback projection preserves `κ`-presentable objects. -/
theorem π₁_preservesCardinalPresentable : (π₁ F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    ((isCardinalPresentable_categoricalPullback_iff F G κ lam hlam₀ hlamκ X).mp hX).1

include lam hlam₀ hlamκ in
/-- The second categorical-pullback projection preserves `κ`-presentable objects. -/
theorem π₂_preservesCardinalPresentable : (π₂ F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    ((isCardinalPresentable_categoricalPullback_iff F G κ lam hlam₀ hlamκ X).mp hX).2

end PullbackAccessibility

end CategoryTheory.Limits.CategoricalPullback
