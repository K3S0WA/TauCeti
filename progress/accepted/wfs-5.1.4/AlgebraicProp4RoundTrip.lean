/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicProp4
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraLaws
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraDoubleCells
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicAlgebraReconstruction

/-!
# The composition round trip in Bourke--Garner Proposition 4

This file compares the input algebra composition with the vertical composition induced by the
reconstructed algebraic weak factorization system. The comparison is made on full exact-arrow
algebras and indexed vertical algebras. Its algebraic core is the final paragraph of Proposition 4:
a common square is a free-algebra morphism into both composites, and its unit adjunct is the
identity square, so free-algebra uniqueness identifies the two full algebra structures.
-/

public section

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.RoundTrip

open CategoryTheory FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}

/-- Convert an input exact-arrow algebra to an algebra for the reconstructed AWFS. All fields are
literally reused; in particular, this does not discard the monad associativity equation. -/
@[expose] def toReconstructedAlgebra {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraOn M f) :
    AlgebraicWFS.AlgebraOn D.toAlgebraicWFS f where
  str := a.str
  unit := a.unit
  assoc := a.assoc

/-- Convert an algebra for the reconstructed AWFS back to the input monad presentation. -/
@[expose] def ofReconstructedAlgebra {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraicWFS.AlgebraOn D.toAlgebraicWFS f) :
    AlgebraOn M f where
  str := a.str
  unit := a.unit
  assoc := a.assoc

@[simp] lemma toReconstructedAlgebra_str {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraOn M f) :
    (toReconstructedAlgebra D a).str = a.str := rfl

@[simp] lemma ofReconstructedAlgebra_str {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraicWFS.AlgebraOn D.toAlgebraicWFS f) :
    (ofReconstructedAlgebra D a).str = a.str := rfl

@[simp] theorem ofReconstructedAlgebra_to {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraOn M f) :
    ofReconstructedAlgebra D (toReconstructedAlgebra D a) = a := by
  apply AlgebraOn.ext
  rfl

@[simp] theorem toReconstructedAlgebra_of {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f : Arrow C} (a : AlgebraicWFS.AlgebraOn D.toAlgebraicWFS f) :
    toReconstructedAlgebra D (ofReconstructedAlgebra D a) = a := by
  apply AlgebraicWFS.AlgebraOn.ext
  rfl

/-- Convert an indexed input algebra to an indexed algebra for the reconstructed AWFS. -/
@[expose] def toReconstructedVertical {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y : C} (f : VerticalAlgebra M X Y) :
    AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS X Y where
  hom := f.hom
  algebra := toReconstructedAlgebra D f.algebra

/-- Convert an indexed algebra for the reconstructed AWFS back to the input presentation. -/
@[expose] def ofReconstructedVertical {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y : C} (f : AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS X Y) :
    VerticalAlgebra M X Y where
  hom := f.hom
  algebra := ofReconstructedAlgebra D f.algebra

@[simp] theorem ofReconstructedVertical_to {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y : C} (f : VerticalAlgebra M X Y) :
    ofReconstructedVertical D (toReconstructedVertical D f) = f := by
  cases f
  rfl

@[simp] theorem toReconstructedVertical_of {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y : C} (f : AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS X Y) :
    toReconstructedVertical D (ofReconstructedVertical D f) = f := by
  cases f
  rfl

/-- The exact-arrow algebra morphism adapter preserves the underlying square and compatibility. -/
@[expose] def toReconstructedHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f g : Arrow C} {a : AlgebraOn M f} {b : AlgebraOn M g} {square : f ⟶ g}
    (α : AlgebraHomOn a b square) :
    AlgebraicWFS.AlgebraHomOn D.toAlgebraicWFS (toReconstructedAlgebra D a)
      (toReconstructedAlgebra D b) where
  square := square
  comm := α.comm

/-- Convert a forward exact-arrow algebra morphism back to the input presentation. -/
theorem ofReconstructedHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {f g : Arrow C}
    {a : AlgebraicWFS.AlgebraOn D.toAlgebraicWFS f}
    {b : AlgebraicWFS.AlgebraOn D.toAlgebraicWFS g}
    (α : AlgebraicWFS.AlgebraHomOn D.toAlgebraicWFS a b) :
    AlgebraHomOn (ofReconstructedAlgebra D a) (ofReconstructedAlgebra D b) α.square where
  comm := α.comm

/-- The reconstructed free algebra is the adapter of the input free algebra. -/
@[simp] theorem toReconstructedAlgebra_free {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) (f : Arrow C) :
    toReconstructedAlgebra D (M.freeAlgebraOn f) =
      AlgebraicWFS.freeAlgebraOn D.toAlgebraicWFS f := by
  apply AlgebraicWFS.AlgebraOn.ext
  rfl

/-- Convert a forward algebra cell to the exact-arrow input presentation. -/
theorem ofReconstructedCell {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {a b c d : C} {p : a ⟶ b} {q : c ⟶ d}
    {l : AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS a c}
    {r : AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS b d}
    (α : AlgebraicWFS.AlgebraCell D.toAlgebraicWFS p q l r) :
    AlgebraHomOn (ofReconstructedVertical D l).algebra (ofReconstructedVertical D r).algebra
      α.square where
  comm := α.comm

namespace AlgebraOn

variable {F : FunctorialFactorizationData L R} {M : RightMonad F}

/-- Free-algebra uniqueness in the form used by the last paragraph of Proposition 4. If one and
the same square is an algebra map from the free algebra on `f` into two algebras on `f`, and its
unit adjunct is the identity square, then the two full algebra structures coincide. -/
theorem eq_of_common_free_map {f : Arrow C} {a b : AlgebraOn M f} {square : F.rFun.obj f ⟶ f}
    (ha : AlgebraHomOn (M.freeAlgebraOn f) a square)
    (hb : AlgebraHomOn (M.freeAlgebraOn f) b square)
    (hpoint : F.point.app f ≫ square = 𝟙 f) : a = b := by
  let θa : M.toMonad.free.obj f ⟶ a.toMonadAlgebra := ha.toMonadHom
  let θb : M.toMonad.free.obj f ⟶ b.toMonadAlgebra := hb.toMonadHom
  have ea : θa = AlgebraOn.freeHom a (𝟙 f) := by
    apply (M.toMonad.adj.homEquiv f a.toMonadAlgebra).injective
    simp only [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map]
    exact hpoint.trans (AlgebraOn.point_comp_freeHom a (𝟙 f)).symm
  have eb : θb = AlgebraOn.freeHom b (𝟙 f) := by
    apply (M.toMonad.adj.homEquiv f b.toMonadAlgebra).injective
    simp only [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map]
    exact hpoint.trans (AlgebraOn.point_comp_freeHom b (𝟙 f)).symm
  have ha' : square = a.str := by
    have h := congrArg (fun θ => θ.f) ea
    change square = F.rFun.map (𝟙 f) ≫ a.str at h
    simpa only [Functor.map_id, Category.id_comp] using h
  have hb' : square = b.str := by
    have h := congrArg (fun θ => θ.f) eb
    change square = F.rFun.map (𝟙 f) ≫ b.str at h
    simpa only [Functor.map_id, Category.id_comp] using h
  apply AlgebraOn.ext
  exact ha'.symm.trans hb'

end AlgebraOn

/-- The square from a composite underlying arrow to its second composable algebra. -/
@[expose] def secondExtensionSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    Arrow.mk (f.hom ≫ g.hom) ⟶ g.toArrow :=
  Arrow.homMk f.hom (𝟙 Z) (by simp)

/-- The free-algebra extension of `secondExtensionSquare`. -/
@[expose] def secondExtensionMap {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :=
  AlgebraOn.freeHom g.algebra (secondExtensionSquare f g)

/-- The square from `L (f ≫ g)` to the first algebra, using the left component of the second
free extension as its lower horizontal map. -/
@[expose] def firstExtensionSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.lFun.obj (Arrow.mk (f.hom ≫ g.hom)) ⟶ f.toArrow :=
  Arrow.homMk (𝟙 X) (secondExtensionMap f g).f.left (by
    have h := congrArg Arrow.Hom.left
      (AlgebraOn.point_comp_freeHom g.algebra (secondExtensionSquare f g))
    change F.i.app (Arrow.mk (f.hom ≫ g.hom)) ≫ (secondExtensionMap f g).f.left = f.hom at h
    change 𝟙 X ≫ f.hom = F.i.app (Arrow.mk (f.hom ≫ g.hom)) ≫ (secondExtensionMap f g).f.left
    rw [Category.id_comp]
    exact h.symm)

/-- The free-algebra extension of `firstExtensionSquare`. -/
@[expose] def firstExtensionMap {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :=
  AlgebraOn.freeHom f.algebra (firstExtensionSquare f g)

/-- The middle horizontal map shared by the two squares in the vertical pasting. -/
lemma firstExtensionMap_right {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (firstExtensionMap f g).f.right = (secondExtensionMap f g).f.left := by
  change (secondExtensionMap f g).f.left ≫ f.algebra.str.right = (secondExtensionMap f g).f.left
  rw [AlgebraOn.str_right]
  exact Category.comp_id _

/-- Canonical form of the first free-algebra square, with the second map's left component as its
lower boundary. -/
@[expose] def firstPastingSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.rFun.obj (F.lFun.obj (Arrow.mk (f.hom ≫ g.hom))) ⟶ f.toArrow :=
  Arrow.homMk (firstExtensionMap f g).f.left (secondExtensionMap f g).f.left (by
    have hw := (firstExtensionMap f g).f.w
    have hr := firstExtensionMap_right f g
    exact hw.trans (congrArg
      (fun t ↦ (F.rFun.obj (F.lFun.obj (Arrow.mk (f.hom ≫ g.hom)))).hom ≫ t) hr))

lemma firstPastingSquare_eq {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    firstPastingSquare f g = (firstExtensionMap f g).f := by
  apply Arrow.hom_ext
  · rfl
  · exact (firstExtensionMap_right f g).symm

/-- Canonical form of the second free-algebra square. -/
@[expose] def secondPastingSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.rFun.obj (Arrow.mk (f.hom ≫ g.hom)) ⟶ g.toArrow :=
  Arrow.homMk (secondExtensionMap f g).f.left (secondExtensionMap f g).f.right
    (secondExtensionMap f g).f.w

lemma secondPastingSquare_eq {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    secondPastingSquare f g = (secondExtensionMap f g).f := by
  apply Arrow.hom_ext <;> rfl

/-- The first exact-arrow free-algebra morphism in the final Proposition 4 diagram. -/
theorem firstPastingHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn (M.freeAlgebraOn (F.lFun.obj (Arrow.mk (f.hom ≫ g.hom)))) f.algebra
      (firstPastingSquare f g) where
  comm := by
    rw [firstPastingSquare_eq]
    exact (firstExtensionMap f g).h

/-- The second exact-arrow free-algebra morphism in the final Proposition 4 diagram. -/
theorem secondPastingHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn (M.freeAlgebraOn (Arrow.mk (f.hom ≫ g.hom))) g.algebra
      (secondPastingSquare f g) where
  comm := by
    rw [secondPastingSquare_eq]
    exact (secondExtensionMap f g).h

/-- The underlying square of the input composition's vertical pasting. -/
@[expose] noncomputable def pastingSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    (D.compositeFree (Arrow.mk (f.hom ≫ g.hom))).toMonadAlgebra.A ⟶
      (D.toCompositionOps.comp f.algebra g.algebra).toMonadAlgebra.A :=
  Arrow.homMk (firstPastingSquare f g).left (secondPastingSquare f g).right
    (verticalComm (firstPastingSquare f g).w (secondPastingSquare f g).w)

/-- Compatibility of the input composition's vertical pasting. -/
theorem pastingHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn (D.compositeFree (Arrow.mk (f.hom ≫ g.hom)))
      (D.toCompositionOps.comp f.algebra g.algebra) (pastingSquare D f g) :=
  D.vCompOn (firstPastingSquare f g).w (secondPastingSquare f g).w
    (firstPastingHomOn f g) (secondPastingHomOn f g)

/-- Composition of exact-arrow algebra morphisms. -/
theorem compHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {f g h : Arrow C} {a : AlgebraOn M f} {b : AlgebraOn M g} {c : AlgebraOn M h}
    {square₁ : f ⟶ g} {square₂ : g ⟶ h}
    (α : AlgebraHomOn a b square₁) (β : AlgebraHomOn b c square₂) :
    AlgebraHomOn a c (square₁ ≫ square₂) where
  comm := by
    calc
      F.rFun.map (square₁ ≫ square₂) ≫ c.str = (F.rFun.map square₁ ≫ F.rFun.map square₂) ≫ c.str :=
        congrArg (fun t ↦ t ≫ c.str) (F.rFun.map_comp square₁ square₂)
      _ = F.rFun.map square₁ ≫ (F.rFun.map square₂ ≫ c.str) := Category.assoc _ _ _
      _ = F.rFun.map square₁ ≫ (b.str ≫ square₂) := congrArg (fun t ↦ F.rFun.map square₁ ≫ t) β.comm
      _ = (F.rFun.map square₁ ≫ b.str) ≫ square₂ := (Category.assoc _ _ _).symm
      _ = (a.str ≫ square₁) ≫ square₂ := congrArg (fun t ↦ t ≫ square₂) α.comm
      _ = a.str ≫ square₁ ≫ square₂ := Category.assoc _ _ _

/-- The common free-algebra square into the input composite. -/
@[expose] noncomputable def originalComparisonSquare {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.rFun.obj (Arrow.mk (f.hom ≫ g.hom)) ⟶ Arrow.mk (f.hom ≫ g.hom) :=
  D.freeToCompositeSquare (Arrow.mk (f.hom ≫ g.hom)) ≫ pastingSquare D f g

/-- The input-composition interpretation of the common free-algebra square. -/
theorem originalComparisonHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn (M.freeAlgebraOn (Arrow.mk (f.hom ≫ g.hom)))
      (D.toCompositionOps.comp f.algebra g.algebra) (originalComparisonSquare D f g) :=
  compHomOn (D.freeToCompositeHomOn (Arrow.mk (f.hom ≫ g.hom))) (pastingHomOn D f g)

/-- Precomposing the common comparison square with the point gives the identity square. -/
theorem point_comp_originalComparisonSquare {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.point.app (Arrow.mk (f.hom ≫ g.hom)) ≫ originalComparisonSquare D f g =
      𝟙 (Arrow.mk (f.hom ≫ g.hom)) := by
  rw [originalComparisonSquare]
  let h := Arrow.mk (f.hom ≫ g.hom)
  have hcat : F.point.app h ≫ (D.freeToCompositeSquare h ≫ pastingSquare D f g) =
      (F.point.app h ≫ D.freeToCompositeSquare h) ≫ pastingSquare D f g :=
    (Category.assoc _ _ _).symm
  have hraw : F.point.app h ≫ D.freeToCompositeSquare h =
      F.point.app h ≫ (D.freeToComposite h).f :=
    congrArg (fun t ↦ F.point.app h ≫ t) (D.freeToCompositeSquare_eq h)
  have hunit : F.point.app h ≫ (D.freeToComposite h).f = D.extensionSquare h :=
    D.point_comp_freeToComposite h
  have hfinal : D.extensionSquare h ≫ pastingSquare D f g = 𝟙 h := by
    apply Arrow.hom_ext
    · have hp := congrArg Arrow.Hom.left
        (AlgebraOn.point_comp_freeHom f.algebra (firstExtensionSquare f g))
      change F.i.app (Arrow.mk (F.i.app (Arrow.mk (f.hom ≫ g.hom)))) ≫
        (firstExtensionMap f g).f.left = 𝟙 X at hp
      exact hp
    · have hr : (secondPastingSquare f g).right = 𝟙 Z := by
        have hs : (secondExtensionSquare f g).right = 𝟙 Z := rfl
        rw [secondPastingSquare_eq]
        change (secondExtensionSquare f g).right ≫ g.algebra.str.right = 𝟙 Z
        rw [AlgebraOn.str_right]
        exact (Category.comp_id _).trans hs
      change 𝟙 Z ≫ (secondPastingSquare f g).right = 𝟙 Z
      rw [hr]
      exact Category.id_comp _
  exact hcat.trans ((congrArg (fun t ↦ t ≫ pastingSquare D f g) hraw).trans
    ((congrArg (fun t ↦ t ≫ pastingSquare D f g) hunit).trans hfinal))

/-- Vertical composition of two algebras transported to the reconstructed AWFS. -/
@[expose] noncomputable def inducedVerticalComposition {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS X Z :=
  (toReconstructedVertical D f).comp (toReconstructedVertical D g)

/-- The first algebra cell in the forward interpretation of the final Proposition 4 diagram. -/
@[expose] noncomputable def forwardFirstCell {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraicWFS.AlgebraCell D.toAlgebraicWFS (firstPastingSquare f g).left
      (secondExtensionMap f g).f.left
      (AlgebraicWFS.freeVerticalAlgebra D.toAlgebraicWFS
        (F.lFun.obj (Arrow.mk (f.hom ≫ g.hom)))) (toReconstructedVertical D f) where
  square := firstPastingSquare f g
  left := rfl
  right := rfl
  comm := (firstPastingHomOn f g).comm

/-- The second algebra cell in the forward interpretation of the final Proposition 4 diagram. -/
@[expose] noncomputable def forwardSecondCell {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraicWFS.AlgebraCell D.toAlgebraicWFS (secondExtensionMap f g).f.left
      (secondExtensionMap f g).f.right
      (AlgebraicWFS.Reconstruction.secondFreeVerticalAlgebra D.toAlgebraicWFS
        (Arrow.mk (f.hom ≫ g.hom))) (toReconstructedVertical D g) where
  square := secondPastingSquare f g
  left := rfl
  right := rfl
  comm := (secondPastingHomOn f g).comm

/-- Actual vertical pasting of the two forward algebra cells. -/
@[expose] noncomputable def forwardPastingCell {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :=
  AlgebraicWFS.AlgebraCell.vComp D.toAlgebraicWFS (forwardFirstCell D f g)
    (forwardSecondCell D f g)

/-- Compatibility of the forward composite free-algebra pasting. -/
theorem forwardPastingHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn
      (ofReconstructedAlgebra D
        (AlgebraicWFS.Reconstruction.freeCompositeVerticalAlgebra D.toAlgebraicWFS
          (Arrow.mk (f.hom ≫ g.hom))).algebra)
      (ofReconstructedVertical D (inducedVerticalComposition D f g)).algebra
      (forwardPastingCell D f g).square :=
  ofReconstructedHomOn D (AlgebraicWFS.AlgebraCell.vCompAlgebraHom D.toAlgebraicWFS
    (forwardFirstCell D f g) (forwardSecondCell D f g))

/-- The generic (2.11) map into the forward composite of free algebras, in the input monad
presentation. -/
theorem forwardFreeCompositeHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) (h : Arrow C) :
    AlgebraHomOn (M.freeAlgebraOn h)
      (ofReconstructedAlgebra D
        (AlgebraicWFS.Reconstruction.freeCompositeVerticalAlgebra D.toAlgebraicWFS h).algebra)
      (AlgebraicWFS.Reconstruction.freeCompositeDeltaSquare D.toAlgebraicWFS h) :=
  ofReconstructedHomOn D
    (AlgebraicWFS.Reconstruction.freeCompositeDeltaHomOn D.toAlgebraicWFS h)

/-- The square obtained from forward (2.11) and forward vertical pasting. -/
@[expose] noncomputable def forwardComparisonSquare {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    F.rFun.obj (Arrow.mk (f.hom ≫ g.hom)) ⟶ Arrow.mk (f.hom ≫ g.hom) :=
  AlgebraicWFS.Reconstruction.freeCompositeDeltaSquare D.toAlgebraicWFS
    (Arrow.mk (f.hom ≫ g.hom)) ≫ (forwardPastingCell D f g).square

/-- The reconstructed-AWFS interpretation of the common comparison square. -/
theorem forwardComparisonHomOn {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraHomOn (M.freeAlgebraOn (Arrow.mk (f.hom ≫ g.hom)))
      (ofReconstructedVertical D (inducedVerticalComposition D f g)).algebra
      (forwardComparisonSquare D f g) :=
  compHomOn (forwardFreeCompositeHomOn D (Arrow.mk (f.hom ≫ g.hom)))
    (forwardPastingHomOn D f g)

/-- Original and reconstructed vertical pastings have the same underlying square. -/
lemma comparisonSquare_eq {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    originalComparisonSquare D f g = forwardComparisonSquare D f g := by
  apply Arrow.hom_ext <;> rfl

/-- The full algebra structure of the induced composite is exactly the input composite. This is
the freeness comparison in the final paragraph of Proposition 4. -/
theorem inducedCompAlgebra_eq_input {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    ofReconstructedAlgebra D (inducedVerticalComposition D f g).algebra =
      D.toCompositionOps.comp f.algebra g.algebra := by
  have hf := forwardComparisonHomOn D f g
  rw [← comparisonSquare_eq D f g] at hf
  symm
  exact AlgebraOn.eq_of_common_free_map (f := Arrow.mk (f.hom ≫ g.hom))
    (originalComparisonHomOn D f g) hf (point_comp_originalComparisonSquare D f g)

/-- Equality of full indexed algebras, not merely of their underlying arrows or monad data. -/
theorem inducedVerticalComposition_eq_input {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) {X Y Z : C}
    (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    ofReconstructedVertical D (inducedVerticalComposition D f g) = D.vcomp f g := by
  apply VerticalAlgebra.ext
    (f := ofReconstructedVertical D (inducedVerticalComposition D f g))
    (g := D.vcomp f g) rfl
  exact heq_of_eq (inducedCompAlgebra_eq_input D f g)

/-- The same round trip stated with the transported input composite on the forward side. -/
theorem toReconstructedVertical_comp {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    toReconstructedVertical D (D.vcomp f g) = inducedVerticalComposition D f g := by
  have h := congrArg (fun v ↦ toReconstructedVertical D v)
    (inducedVerticalComposition_eq_input D f g)
  rw [toReconstructedVertical_of] at h
  exact h.symm

/-- The induced canonical lifting operation of the transported input composite is exactly the
two-stage operation of the reconstructed AWFS. -/
theorem ofAlgebra_input_comp {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} (f : VerticalAlgebra M X Y) (g : VerticalAlgebra M Y Z) :
    AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra
      (toReconstructedVertical D (D.vcomp f g)).algebra =
      AlgebraicWFS.CoalgebraLiftOperation.compOperation
        (toReconstructedVertical D f) (toReconstructedVertical D g) := by
  have h := congrArg (fun a ↦ toReconstructedAlgebra D a)
    (inducedCompAlgebra_eq_input D f g)
  rw [toReconstructedAlgebra_of] at h
  exact (congrArg (fun a ↦ AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra a) h.symm).trans
    (AlgebraicWFS.CoalgebraLiftOperation.ofAlgebra_compAlgebra
      (toReconstructedVertical D f) (toReconstructedVertical D g))

/-- The reconstructed identity vertical algebra. -/
@[expose] noncomputable def inducedVerticalIdentity {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) (X : C) :
    AlgebraicWFS.VerticalAlgebra D.toAlgebraicWFS X X :=
  AlgebraicWFS.CoalgebraLiftOperation.identityVerticalAlgebra (A := D.toAlgebraicWFS) X

/-- The reconstructed identity, as an operation of the input monad. -/
@[expose] noncomputable def inducedCompositionOps {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) : CompositionOps M where
  identity X := ofReconstructedAlgebra D (inducedVerticalIdentity D X).algebra
  comp {X Y Z} {f} {g} a b :=
    ofReconstructedAlgebra D (inducedVerticalComposition D
      (⟨f, a⟩ : VerticalAlgebra M X Y) (⟨g, b⟩ : VerticalAlgebra M Y Z)).algebra

@[simp] lemma inducedCompositionOps_identity {F : FunctorialFactorizationData L R}
    {M : RightMonad F} (D : Composition M) (X : C) :
    (inducedCompositionOps D).identity X = D.toCompositionOps.identity X := by
  exact (M.canonicalIdentityAlgebra_unique ((inducedCompositionOps D).identity X)).trans
    (M.canonicalIdentityAlgebra_unique (D.toCompositionOps.identity X)).symm

@[simp] lemma inducedCompositionOps_comp {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : AlgebraOn M (Arrow.mk f)) (b : AlgebraOn M (Arrow.mk g)) :
    (inducedCompositionOps D).comp a b = D.toCompositionOps.comp a b := by
  exact inducedCompAlgebra_eq_input D (⟨f, a⟩ : VerticalAlgebra M X Y)
    (⟨g, b⟩ : VerticalAlgebra M Y Z)

/-- Extensionality for nullary/binary operation packages. All remaining `Composition` fields are
propositions and therefore need no data-level comparison. -/
theorem compositionOps_ext {F : FunctorialFactorizationData L R} {M : RightMonad F}
    {O₁ O₂ : CompositionOps M}
    (hidentity : ∀ X, O₁.identity X = O₂.identity X)
    (hcomp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (a : AlgebraOn M (Arrow.mk f)) (b : AlgebraOn M (Arrow.mk g)),
      O₁.comp (X := X) (Y := Y) (Z := Z) (f := f) (g := g) a b =
        O₂.comp (X := X) (Y := Y) (Z := Z) (f := f) (g := g) a b) : O₁ = O₂ := by
  cases O₁ with
  | mk identity₁ comp₁ =>
    cases O₂ with
    | mk identity₂ comp₂ =>
      simp only [CompositionOps.mk.injEq]
      constructor
      · funext X
        exact hidentity X
      · funext X Y Z f g a b
        exact hcomp a b

/-- The full nullary and binary operation packages round trip definitionally up to the proved
component equalities; no equality of monads is used here. -/
theorem inducedCompositionOps_eq_input {F : FunctorialFactorizationData L R} {M : RightMonad F}
    (D : Composition M) : inducedCompositionOps D = D.toCompositionOps := by
  apply compositionOps_ext
  · intro X
    exact inducedCompositionOps_identity D X
  · intro X Y Z f g a b
    exact inducedCompositionOps_comp D a b

end CategoryTheory.MorphismProperty.AlgebraicWFS.Prop4.RoundTrip
