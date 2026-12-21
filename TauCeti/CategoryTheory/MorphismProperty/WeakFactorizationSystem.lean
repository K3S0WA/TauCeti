/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# Weak factorization systems

For a class of morphisms `T`, if every morphism factors as a morphism in `T.rlp.llp` followed by
one in `T.rlp`, then these two classes form a weak factorization system
(`CategoryTheory.MorphismProperty.isWeakFactorizationSystem_llp_rlp`).

We also construct the weak factorization systems induced on an opposite category, on over and
under categories, and on a product of two categories. For a functorial factorization realizing a
weak factorization system, we identify its two classes with the retract closures of its left and
right maps, and deduce that these are the only classes it realizes.
-/

public section

universe v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- If every morphism factors as a morphism in `T.rlp.llp` followed by one in `T.rlp`, then these
two classes form a weak factorization system. -/
lemma isWeakFactorizationSystem_llp_rlp (T : MorphismProperty C)
    [HasFactorization T.rlp.llp T.rlp] : IsWeakFactorizationSystem T.rlp.llp T.rlp :=
  { rlp := rlp_llp_rlp T, llp := rfl }

namespace MapFactorizationData

variable {W₁ W₂ : MorphismProperty C}

/-- Lift a factorization of the underlying morphism to an over category. -/
def over {X : C} {A B : Over X} {f : A ⟶ B}
    (h : MapFactorizationData W₁ W₂ f.left) :
    MapFactorizationData (W₁.over (X := X)) (W₂.over (X := X)) f where
  Z := CategoryTheory.Over.mk (h.p ≫ B.hom)
  i := CategoryTheory.Over.homMk h.i (by
    dsimp
    rw [← Category.assoc, h.fac]
    exact CategoryTheory.Over.w f)
  p := CategoryTheory.Over.homMk h.p (by rfl)
  fac := by
    ext
    exact h.fac
  hi := h.hi
  hp := h.hp

/-- Lift a factorization of the underlying morphism to an under category. -/
def under {X : C} {A B : Under X} {f : A ⟶ B}
    (h : MapFactorizationData W₁ W₂ f.right) :
    MapFactorizationData (W₁.under (X := X)) (W₂.under (X := X)) f where
  Z := CategoryTheory.Under.mk (A.hom ≫ h.i)
  i := CategoryTheory.Under.homMk h.i (by rfl)
  p := CategoryTheory.Under.homMk h.p (by
    dsimp
    rw [Category.assoc, h.fac]
    exact CategoryTheory.Under.w f)
  fac := by
    ext
    exact h.fac
  hi := h.hi
  hp := h.hp

/-- Factor a morphism in a product category using factorizations of both components. -/
def prod {C' : Type u'} [Category.{v'} C'] {V₁ V₂ : MorphismProperty C'}
    {A B : C × C'} {f : A ⟶ B}
    (h : MapFactorizationData W₁ W₂ f.1)
    (h' : MapFactorizationData V₁ V₂ f.2) :
    MapFactorizationData (W₁.prod V₁) (W₂.prod V₂) f where
  Z := (h.Z, h'.Z)
  i := (h.i, h'.i)
  p := (h.p, h'.p)
  fac := Prod.ext h.fac h'.fac
  hi := ⟨h.hi, h'.hi⟩
  hp := ⟨h.hp, h'.hp⟩

end MapFactorizationData

/-- Factorizations in a category induce factorizations in every over category. -/
instance hasFactorization_over (W₁ W₂ : MorphismProperty C) (X : C)
    [HasFactorization W₁ W₂] :
    HasFactorization (W₁.over (X := X)) (W₂.over (X := X)) where
  nonempty_mapFactorizationData f := ⟨(factorizationData W₁ W₂ f.left).over⟩

/-- Factorizations in a category induce factorizations in every under category. -/
instance hasFactorization_under (W₁ W₂ : MorphismProperty C) (X : C)
    [HasFactorization W₁ W₂] :
    HasFactorization (W₁.under (X := X)) (W₂.under (X := X)) where
  nonempty_mapFactorizationData f := ⟨(factorizationData W₁ W₂ f.right).under⟩

/-- Factorizations on two categories induce componentwise factorizations on their product. -/
instance hasFactorization_prod {C' : Type u'} [Category.{v'} C']
    (W₁ W₂ : MorphismProperty C) (V₁ V₂ : MorphismProperty C')
    [HasFactorization W₁ W₂] [HasFactorization V₁ V₂] :
    HasFactorization (W₁.prod V₁) (W₂.prod V₂) where
  nonempty_mapFactorizationData f :=
    ⟨(factorizationData W₁ W₂ f.1).prod (factorizationData V₁ V₂ f.2)⟩

/-- A componentwise morphism property on a product is stable under retracts
if its components are. -/
instance isStableUnderRetracts_prod {C' : Type u'} [Category.{v'} C']
    (W : MorphismProperty C) (V : MorphismProperty C')
    [W.IsStableUnderRetracts] [V.IsStableUnderRetracts] :
    (W.prod V).IsStableUnderRetracts where
  of_retract h hg :=
    ⟨of_retract (h.map (Prod.fst C C')) hg.1,
      of_retract (h.map (Prod.snd C C')) hg.2⟩

namespace CommSq.HasLift

/-- A lift of the underlying square in an under category determines a lift above it. -/
lemma under {S : C} {X₁ X₂ X₃ X₄ : Under S}
    {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    {sq : CommSq t l r b}
    [CommSq.HasLift (f := t.right) (i := l.right) (p := r.right) (g := b.right)
      (sq.map (CategoryTheory.Under.forget _))] : sq.HasLift := by
  let sq' := sq.map (CategoryTheory.Under.forget S)
  dsimp at sq'
  exact ⟨⟨{
    l := CategoryTheory.Under.homMk sq'.lift (by
      rw [← CategoryTheory.Under.w l, Category.assoc, sq'.fac_left,
        CategoryTheory.Under.w t])
  }⟩⟩

end CommSq.HasLift

namespace HasLiftingProperty

/-- The lifting property in an under category is created by its forgetful functor. -/
lemma under {S : C} {A B X Y : Under S}
    (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i.right p.right] :
    HasLiftingProperty i p := ⟨fun _ ↦ .under⟩

/-- Componentwise lifting properties give a lifting property in a product category. -/
lemma prod {C' : Type u'} [Category.{v'} C'] {A B X Y : C × C'}
    (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i.1 p.1] [HasLiftingProperty i.2 p.2] :
    HasLiftingProperty i p where
  sq_hasLift := fun {f g} sq ↦ by
    let sq₁ : CommSq f.1 i.1 p.1 g.1 := ⟨congrArg (fun k ↦ k.1) sq.w⟩
    let sq₂ : CommSq f.2 i.2 p.2 g.2 := ⟨congrArg (fun k ↦ k.2) sq.w⟩
    exact CommSq.HasLift.mk'
      { l := (sq₁.lift, sq₂.lift)
        fac_left := Prod.ext sq₁.fac_left sq₂.fac_left
        fac_right := Prod.ext sq₁.fac_right sq₂.fac_right }

end HasLiftingProperty

/-- The left class of a weak factorization system is stable under retracts. -/
lemma IsWeakFactorizationSystem.isStableUnderRetracts_left
    (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] :
    W₁.IsStableUnderRetracts := by
  rw [← llp_eq_of_wfs W₁ W₂]
  infer_instance

/-- The right class of a weak factorization system is stable under retracts. -/
lemma IsWeakFactorizationSystem.isStableUnderRetracts_right
    (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] :
    W₂.IsStableUnderRetracts := by
  rw [← rlp_eq_of_wfs W₁ W₂]
  infer_instance

/-- Inverse images under the forgetful functor from an over category preserve retract stability. -/
instance isStableUnderRetracts_over (W : MorphismProperty C) (X : C)
    [W.IsStableUnderRetracts] : (W.over (X := X)).IsStableUnderRetracts :=
  inferInstanceAs ((W.inverseImage (CategoryTheory.Over.forget X)).IsStableUnderRetracts)

/-- Inverse images under the forgetful functor from an under category preserve retract stability. -/
instance isStableUnderRetracts_under (W : MorphismProperty C) (X : C)
    [W.IsStableUnderRetracts] : (W.under (X := X)).IsStableUnderRetracts :=
  inferInstanceAs ((W.inverseImage (CategoryTheory.Under.forget X)).IsStableUnderRetracts)

/-- A weak factorization system induces one on the opposite category, with the classes reversed. -/
instance isWeakFactorizationSystem_op (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : IsWeakFactorizationSystem W₂.op W₁.op := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ by
    have h := hasLiftingProperty_of_wfs p.unop i.unop hp hi
    simpa using h.op)

/-- A weak factorization system induces one on every over category. -/
instance isWeakFactorizationSystem_over (W₁ W₂ : MorphismProperty C) (X : C)
    [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem (W₁.over (X := X)) (W₂.over (X := X)) := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ by
    let _ : HasLiftingProperty i.left p.left := hasLiftingProperty_of_wfs _ _ hi hp
    exact HasLiftingProperty.over i p)

/-- A weak factorization system induces one on every under category. -/
instance isWeakFactorizationSystem_under (W₁ W₂ : MorphismProperty C) (X : C)
    [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem (W₁.under (X := X)) (W₂.under (X := X)) := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ by
    let _ : HasLiftingProperty i.right p.right := hasLiftingProperty_of_wfs _ _ hi hp
    exact HasLiftingProperty.under i p)

/-- Weak factorization systems on two categories induce a componentwise one on their product. -/
instance isWeakFactorizationSystem_prod {C' : Type u'} [Category.{v'} C']
    (W₁ W₂ : MorphismProperty C) (V₁ V₂ : MorphismProperty C')
    [IsWeakFactorizationSystem W₁ W₂] [IsWeakFactorizationSystem V₁ V₂] :
    IsWeakFactorizationSystem (W₁.prod V₁) (W₂.prod V₂) := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left V₁ V₂
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right V₁ V₂
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp ↦ by
    let _ : HasLiftingProperty i.1 p.1 := hasLiftingProperty_of_wfs _ _ hi.1 hp.1
    let _ : HasLiftingProperty i.2 p.2 := hasLiftingProperty_of_wfs _ _ hi.2 hp.2
    exact HasLiftingProperty.prod i p)

namespace FunctorialFactorizationData

variable {W₁ W₂ : MorphismProperty C} (data : FunctorialFactorizationData W₁ W₂)

/-- The class of left maps occurring in a functorial factorization. -/
def leftMaps : MorphismProperty C :=
  ofHoms (fun f : CategoryTheory.Arrow C ↦ data.i.app f)

/-- The class of right maps occurring in a functorial factorization. -/
def rightMaps : MorphismProperty C :=
  ofHoms (fun f : CategoryTheory.Arrow C ↦ data.p.app f)

/-- Every left factorization map belongs to `leftMaps`. -/
lemma mem_leftMaps (f : CategoryTheory.Arrow C) : data.leftMaps (data.i.app f) := ofHoms.mk f

/-- Every right factorization map belongs to `rightMaps`. -/
lemma mem_rightMaps (f : CategoryTheory.Arrow C) : data.rightMaps (data.p.app f) := ofHoms.mk f

/-- The left factorization maps lie in the class they realize. -/
lemma leftMaps_le : data.leftMaps ≤ W₁ := (ofHoms_le_iff _ _).2 data.hi

/-- The right factorization maps lie in the class they realize. -/
lemma rightMaps_le : data.rightMaps ≤ W₂ := (ofHoms_le_iff _ _).2 data.hp

/-- In a WFS realized by `data`, the left class is the retract closure of its left maps. -/
lemma leftClass_eq_retracts [IsWeakFactorizationSystem W₁ W₂] :
    W₁ = data.leftMaps.retracts := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  apply le_antisymm
  · intro X Y f hf
    let _ : HasLiftingProperty f (data.p.app (CategoryTheory.Arrow.mk f)) :=
      hasLiftingProperty_of_wfs _ _ hf (data.hp _)
    exact ⟨X, data.Z.obj (CategoryTheory.Arrow.mk f),
      data.i.app (CategoryTheory.Arrow.mk f),
      RetractArrow.ofLeftLiftingProperty data.fac_app, data.mem_leftMaps _⟩
  · exact retracts_le_iff.2 data.leftMaps_le

/-- In a WFS realized by `data`, the right class is the retract closure of its right maps. -/
lemma rightClass_eq_retracts [IsWeakFactorizationSystem W₁ W₂] :
    W₂ = data.rightMaps.retracts := by
  let _ := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  apply le_antisymm
  · intro X Y f hf
    let _ : HasLiftingProperty (data.i.app (CategoryTheory.Arrow.mk f)) f :=
      hasLiftingProperty_of_wfs _ _ (data.hi _) hf
    exact ⟨data.Z.obj (CategoryTheory.Arrow.mk f), Y,
      data.p.app (CategoryTheory.Arrow.mk f),
      RetractArrow.ofRightLiftingProperty
        (i := data.i.app (CategoryTheory.Arrow.mk f)) data.fac_app,
      data.mem_rightMaps _⟩
  · exact retracts_le_iff.2 data.rightMaps_le

/-- A functorial factorization realizes at most one weak factorization system. -/
lemma wfs_unique [IsWeakFactorizationSystem W₁ W₂]
    {V₁ V₂ : MorphismProperty C} [IsWeakFactorizationSystem V₁ V₂]
    (hi : ∀ f, V₁ (data.i.app f)) (hp : ∀ f, V₂ (data.p.app f)) :
    W₁ = V₁ ∧ W₂ = V₂ := by
  let data' : FunctorialFactorizationData V₁ V₂ :=
    { Z := data.Z
      i := data.i
      p := data.p
      fac := data.fac
      hi := hi
      hp := hp }
  have h₁ : V₁ = data.leftMaps.retracts := by
    simpa only [data', leftMaps] using data'.leftClass_eq_retracts
  have h₂ : V₂ = data.rightMaps.retracts := by
    simpa only [data', rightMaps] using data'.rightClass_eq_retracts
  exact ⟨data.leftClass_eq_retracts.trans h₁.symm,
    data.rightClass_eq_retracts.trans h₂.symm⟩

end FunctorialFactorizationData

end CategoryTheory.MorphismProperty
