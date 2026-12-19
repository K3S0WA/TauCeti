/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import AlgebraicCoalgebraProp4

/-!
# Central distributivity for backward coalgebra reconstruction

This file continues the backward coalgebra form of Bourke--Garner Proposition 4.  Starting only
with the first-factor comonad and the exact-arrow vertical coalgebra composition from
`AlgebraicCoalgebraProp4`, it constructs the canonical central square and proves its four
distributivity equations.  The higher equations use cofree-coalgebra uniqueness and actual
vertical pasting; no algebraic weak factorization system or lifting operation is assumed.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace VerticalComposition

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}
  (V : VerticalComposition K)

/-- The source component of first-factor comultiplication is the identity. -/
lemma comultiplication_app_left (K : FactorizationComonad F) (f : Arrow C) :
    (K.δ.app f).left = 𝟙 f.left := by
  have h := congrArg Arrow.Hom.left (K.left_counit f)
  change (K.δ.app f).left ≫ 𝟙 f.left = 𝟙 f.left at h
  exact (Category.comp_id _).symm.trans h

/-- The square equation for first-factor comultiplication, with its source component simplified. -/
lemma comultiplication_fac (K : FactorizationComonad F) (f : Arrow C) :
    F.i.app f ≫ (K.δ.app f).right = F.i.app (F.lFun.obj f) := by
  have h := (K.δ.app f).w
  change (K.δ.app f).left ≫ F.i.app (F.lFun.obj f) =
    F.i.app f ≫ (K.δ.app f).right at h
  rw [comultiplication_app_left] at h
  exact h.symm.trans (Category.id_comp _)

/-- Comultiplication in canonical form, with a definitional identity source component. -/
@[expose] def comultiplicationSquare (K : FactorizationComonad F) (f : Arrow C) :
    F.lFun.obj f ⟶ F.lFun.obj (F.lFun.obj f) :=
  Arrow.homMk (𝟙 f.left) (K.δ.app f).right
    ((Category.id_comp _).trans (comultiplication_fac K f).symm)

/-- The canonical and raw comultiplication squares agree. -/
lemma comultiplicationSquare_eq (K : FactorizationComonad F) (f : Arrow C) :
    comultiplicationSquare K f = K.δ.app f := by
  apply Arrow.hom_ext
  · exact (comultiplication_app_left K f).symm
  · rfl

/-- Comultiplication is a cell between the corresponding cofree coalgebras; its compatibility
square is precisely coassociativity. -/
theorem comultiplicationCell (K : FactorizationComonad F) (f : Arrow C) :
    Cell (CoalgebraOn.cofree K f) (CoalgebraOn.cofree K (F.lFun.obj f))
      (comultiplicationSquare K f) where
  h := by
    rw [comultiplicationSquare_eq]
    exact K.coassoc f

/-- The canonical central square, with the middle components of comultiplication and reconstructed
multiplication as its two ordinary components. -/
@[expose] def distributivityComponent (f : Arrow C) :
    (F.rFun ⋙ F.lFun).obj f ⟶ (F.lFun ⋙ F.rFun).obj f :=
  Arrow.homMk (K.δ.app f).right (multiplicationRight V f) (by
    have hδ := congrArg Arrow.Hom.right (K.left_counit f)
    have hμ := congrArg Arrow.Hom.left (V.left_unit f)
    exact hδ.trans hμ.symm)

@[simp] lemma distributivityComponent_left (f : Arrow C) :
    (distributivityComponent V f).left = (K.δ.app f).right := rfl

@[simp] lemma distributivityComponent_right (f : Arrow C) :
    (distributivityComponent V f).right = multiplicationRight V f := rfl

/-- Naturality of the central square follows from naturality of comultiplication and reconstructed
multiplication. -/
@[expose] def distributivity : F.rFun ⋙ F.lFun ⟶ F.lFun ⋙ F.rFun where
  app := distributivityComponent V
  naturality f g φ := by
    apply Arrow.hom_ext
    · exact congrArg Arrow.Hom.right (K.δ.naturality φ)
    · exact congrArg Arrow.Hom.left (V.multiplication.naturality φ)

@[simp] lemma distributivity_app (f : Arrow C) :
    V.distributivity.app f = distributivityComponent V f := rfl

/-- Compatibility of the central square with the second-factor unit. -/
theorem Δ_point (f : Arrow C) :
    F.lFun.map (F.point.app f) ≫ V.distributivity.app f = F.point.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · change F.i.app f ≫ (K.δ.app f).right = F.i.app (F.lFun.obj f)
    exact comultiplication_fac K f
  · change F.Z.map (F.point.app f) ≫ multiplicationRight V f = 𝟙 (F.Z.obj f)
    exact congrArg Arrow.Hom.left (V.right_unit f)

/-- Compatibility of the central square with the first-factor counit. -/
theorem Δ_copoint (f : Arrow C) :
    V.distributivity.app f ≫ F.rFun.map (F.copoint.app f) =
      F.copoint.app (F.rFun.obj f) := by
  apply Arrow.hom_ext
  · change (K.δ.app f).right ≫ F.Z.map (F.copoint.app f) = 𝟙 (F.Z.obj f)
    exact congrArg Arrow.Hom.right (K.right_counit f)
  · change multiplicationRight V f ≫ F.p.app f = F.p.app (F.rFun.obj f)
    exact multiplicationSquare_fac V f

/-- The intermediate vertical composite `cofree f ⋆ cofree (LRf)` used in the higher
distributivity comparison. -/
abbrev distributivityIntermediate (f : Arrow C) :
    CoalgebraOn K (F.i.app f ≫ F.i.app (F.lFun.obj (F.rFun.obj f))) :=
  V.comp (CoalgebraOn.cofree K f)
    (CoalgebraOn.cofree K (F.lFun.obj (F.rFun.obj f)))

/-- The first pasting square: the identity on `cofree f` followed by comultiplication at `Rf`. -/
@[expose] def distributivityFirstSquare (f : Arrow C) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.rFun.obj f)) ⟶
      Arrow.mk (F.i.app f ≫ F.i.app (F.lFun.obj (F.rFun.obj f))) :=
  Cell.verticalCompositeSquare (p := 𝟙 f.left) (q := 𝟙 (F.Z.obj f))
    (r := (K.δ.app (F.rFun.obj f)).right) (wα := by simp) (wβ :=
      (comultiplication_fac K (F.rFun.obj f)).trans (Category.id_comp _).symm)

@[simp] lemma distributivityFirstSquare_left (f : Arrow C) :
    (distributivityFirstSquare (K := K) f).left = 𝟙 f.left := rfl

@[simp] lemma distributivityFirstSquare_right (f : Arrow C) :
    (distributivityFirstSquare (K := K) f).right = (K.δ.app (F.rFun.obj f)).right := rfl

/-- Pasting the horizontal identity with the comultiplication cell at `Rf`. -/
theorem distributivityFirstCell (f : Arrow C) :
    Cell (composite V f) (distributivityIntermediate V f) (distributivityFirstSquare (K := K) f) :=
  V.vComp (wα := by simp) (wβ :=
    (comultiplication_fac K (F.rFun.obj f)).trans (Category.id_comp _).symm)
    (Cell.identity (CoalgebraOn.cofree K f)) (comultiplicationCell K (F.rFun.obj f))

/-- The second pasting square: comultiplication at `f` followed by the image of the central
square under `L`. -/
@[expose] def distributivitySecondSquare (f : Arrow C) :
    Arrow.mk (F.i.app f ≫ F.i.app (F.lFun.obj (F.rFun.obj f))) ⟶
      Arrow.mk (F.i.app (F.lFun.obj f) ≫ F.i.app (F.rFun.obj (F.lFun.obj f))) :=
  Cell.verticalCompositeSquare (p := 𝟙 f.left) (q := (K.δ.app f).right)
    (r := (F.lFun.map (distributivityComponent V f)).right)
    (wα := (comultiplicationSquare K f).w.symm)
    (wβ := (F.lFun.map (distributivityComponent V f)).w.symm)

@[simp] lemma distributivitySecondSquare_left (f : Arrow C) :
    (distributivitySecondSquare V f).left = 𝟙 f.left := rfl

@[simp] lemma distributivitySecondSquare_right (f : Arrow C) :
    (distributivitySecondSquare V f).right = F.Z.map (distributivityComponent V f) := rfl

/-- Pasting comultiplication at `f` with the cofree image of the central square. -/
theorem distributivitySecondCell (f : Arrow C) :
    Cell (distributivityIntermediate V f) (composite V (F.lFun.obj f))
      (distributivitySecondSquare V f) :=
  V.vComp (wα := (comultiplicationSquare K f).w.symm)
    (wβ := (F.lFun.map (distributivityComponent V f)).w.symm)
    (comultiplicationCell K f) (Cell.cofreeMap K (distributivityComponent V f))

end VerticalComposition
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace VerticalComposition

open CategoryTheory
open FunctorialFactorizationData

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}
  (V : VerticalComposition K)

@[simp] lemma comultiplicationSquare_left (K : FactorizationComonad F) (f : Arrow C) :
    (comultiplicationSquare K f).left = 𝟙 f.left := rfl

@[simp] lemma comultiplicationSquare_right (K : FactorizationComonad F) (f : Arrow C) :
    (comultiplicationSquare K f).right = (K.δ.app f).right := rfl

/-- The direct path from the two-step cofree composite to the cofree coalgebra on `Lf`:
reconstructed multiplication followed by comultiplication. -/
@[expose] def distributivityLeftHom (f : Arrow C) :
    (composite V f).toCoalgebra ⟶ K.toComonad.cofree.obj (F.lFun.obj f) :=
  V.multiplicationHom f ≫ (comultiplicationCell K f).toHom

/-- The alternative path, using both of the actual vertical pasting cells before reconstructed
multiplication at `Lf`. -/
@[expose] def distributivityRightHom (f : Arrow C) :
    (composite V f).toCoalgebra ⟶ K.toComonad.cofree.obj (F.lFun.obj f) :=
  (distributivityFirstCell V f).toHom ≫ (distributivitySecondCell V f).toHom ≫
    V.multiplicationHom (F.lFun.obj f)

/-- On the direct path, postcomposition with the counit collapses comultiplication by its left
counit law. -/
lemma distributivityLeftHom_counit (f : Arrow C) :
    (distributivityLeftHom V f).f ≫ K.toComonad.ε.app (F.lFun.obj f) =
      (V.multiplicationHom f).f := by
  change ((V.multiplicationHom f).f ≫ comultiplicationSquare K f) ≫
    F.copoint.app (F.lFun.obj f) = (V.multiplicationHom f).f
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (V.multiplicationHom f).f ≫ (k ≫ F.copoint.app (F.lFun.obj f)))
      (comultiplicationSquare_eq K f)).trans
    ((congrArg (fun k => (V.multiplicationHom f).f ≫ k) (K.left_counit f)).trans
      (Category.comp_id _)))

/-- Cofreeness computes the counit square on the alternative path. -/
lemma distributivityRightHom_counit (f : Arrow C) :
    (distributivityRightHom V f).f ≫ K.toComonad.ε.app (F.lFun.obj f) =
      ((distributivityFirstSquare (K := K) f ≫ distributivitySecondSquare V f) ≫
        compositeToOriginal (F.lFun.obj f)) := by
  let j := (distributivityFirstCell V f).toHom ≫ (distributivitySecondCell V f).toHom
  have h := comp_multiplicationHom_counit V (F.lFun.obj f) j
  simp only [distributivityRightHom, Comonad.Coalgebra.comp_f, Cell.toHom_f]
  simp only [j, Comonad.Coalgebra.comp_f, Cell.toHom_f] at h
  exact (congrArg (fun k => k ≫ K.toComonad.ε.app (F.lFun.obj f))
    (Category.assoc _ _ _).symm).trans h

/-- The two counit squares agree.  The middle-component calculation uses commutativity of the
central square and the counit law at `Rf`. -/
lemma distributivity_counit_square (f : Arrow C) :
    (V.multiplicationHom f).f =
      ((distributivityFirstSquare (K := K) f ≫ distributivitySecondSquare V f) ≫
        compositeToOriginal (F.lFun.obj f)) := by
  apply Arrow.hom_ext
  · rw [multiplicationHom_left]
    change 𝟙 f.left = ((𝟙 f.left ≫ 𝟙 f.left) ≫ 𝟙 f.left)
    rw [Category.id_comp, Category.id_comp]
  · change multiplicationRight V f =
      ((K.δ.app (F.rFun.obj f)).right ≫ F.Z.map (distributivityComponent V f)) ≫
        F.p.app (F.rFun.obj (F.lFun.obj f))
    have hp := F.p.naturality (distributivityComponent V f)
    have hδ := congrArg Arrow.Hom.right (K.left_counit (F.rFun.obj f))
    change (K.δ.app (F.rFun.obj f)).right ≫ F.p.app (F.lFun.obj (F.rFun.obj f)) =
      𝟙 (F.Z.obj (F.rFun.obj f)) at hδ
    change F.Z.map (distributivityComponent V f) ≫ F.p.app (F.rFun.obj (F.lFun.obj f)) =
      F.p.app (F.lFun.obj (F.rFun.obj f)) ≫ multiplicationRight V f at hp
    symm
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => (K.δ.app (F.rFun.obj f)).right ≫ k) hp).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ multiplicationRight V f) hδ).trans (Category.id_comp _))

/-- Cofreeness identifies the direct path with the path obtained by vertical pasting. -/
theorem distributivityLeftHom_eq_right (f : Arrow C) :
    distributivityLeftHom V f = distributivityRightHom V f := by
  apply cofree_hom_ext (K := K) (F.lFun.obj f)
  rw [distributivityLeftHom_counit, distributivityRightHom_counit]
  exact distributivity_counit_square V f

/-- The common middle-map identity underlying both higher distributive-law equations. -/
theorem distributivity_middle (f : Arrow C) :
    multiplicationRight V f ≫ (K.δ.app f).right =
      (K.δ.app (F.rFun.obj f)).right ≫ F.Z.map (V.distributivity.app f) ≫
        multiplicationRight V (F.lFun.obj f) := by
  have h := congrArg (fun k => k.f.right) (distributivityLeftHom_eq_right V f)
  change multiplicationRight V f ≫ (K.δ.app f).right =
    (K.δ.app (F.rFun.obj f)).right ≫ F.Z.map (V.distributivity.app f) ≫
      multiplicationRight V (F.lFun.obj f) at h
  exact h

/-- Compatibility of the central square with reconstructed multiplication. -/
theorem Δ_μ (f : Arrow C) :
    F.lFun.map (V.multiplication.app f) ≫ V.distributivity.app f =
      V.distributivity.app (F.rFun.obj f) ≫ F.rFun.map (V.distributivity.app f) ≫
        V.multiplication.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · change multiplicationRight V f ≫ (K.δ.app f).right =
      (K.δ.app (F.rFun.obj f)).right ≫ F.Z.map (V.distributivity.app f) ≫
        multiplicationRight V (F.lFun.obj f)
    exact distributivity_middle V f
  · have h : F.Z.map (V.multiplication.app f) ≫ (V.multiplication.app f).left =
        (V.multiplication.app (F.rFun.obj f)).left ≫ (V.multiplication.app f).left :=
      congrArg Arrow.Hom.left (V.assocMultiplication f)
    have hi := h.trans (Category.comp_id
      ((V.multiplication.app (F.rFun.obj f)).left ≫ (V.multiplication.app f).left)).symm |>.trans
        (Category.assoc _ _ _)
    simpa only [Arrow.comp_left, Arrow.comp_right, lFun_map_right, rFun_map_left,
      rFun_map_right, distributivity_app, distributivityComponent_right, multiplication_app,
      multiplicationSquare_left, multiplicationSquare_right, rFun_obj_left, rFun_obj_right,
      lFun_obj_left, lFun_obj_right,
      Functor.comp_obj, Category.assoc] using hi

/-- Compatibility of the central square with comultiplication. -/
theorem Δ_δ (f : Arrow C) :
    V.distributivity.app f ≫ F.rFun.map (K.δ.app f) =
      K.δ.app (F.rFun.obj f) ≫ F.lFun.map (V.distributivity.app f) ≫
        V.distributivity.app (F.lFun.obj f) := by
  apply Arrow.hom_ext
  · have h := congrArg Arrow.Hom.right (K.coassoc f)
    simpa only [Arrow.comp_left, Arrow.comp_right, lFun_map_left, lFun_map_right,
      rFun_map_left, comultiplication_app_left, distributivity_app, distributivityComponent_left,
      rFun_obj_left, rFun_obj_right, lFun_obj_left, lFun_obj_right, Functor.comp_obj,
      Category.id_comp, Category.assoc] using h
  · change multiplicationRight V f ≫ (K.δ.app f).right =
      (K.δ.app (F.rFun.obj f)).right ≫ F.Z.map (V.distributivity.app f) ≫
        multiplicationRight V (F.lFun.obj f)
    exact distributivity_middle V f

/-- Bourke--Garner Proposition 4, coalgebra form: extend the given first-factor comonad to a
genuine algebraic weak factorization system using vertical composition of its coalgebras. -/
@[expose] def toAlgebraicWFS : AlgebraicWFS ℒ ℛ where
  fact := F
  δ := K.δ
  μ := V.multiplication
  left_counit := K.left_counit
  right_counit := K.right_counit
  coassoc := K.coassoc
  left_unit := V.left_unit
  right_unit := V.right_unit
  assoc := V.assocMultiplication
  Δ := V.distributivity
  Δ_left f := distributivityComponent_left V f
  Δ_right f := distributivityComponent_right V f
  Δ_point := V.Δ_point
  Δ_copoint := V.Δ_copoint
  Δ_μ := V.Δ_μ
  Δ_δ := V.Δ_δ

@[simp] lemma toAlgebraicWFS_fact : V.toAlgebraicWFS.fact = F := rfl
@[simp] lemma toAlgebraicWFS_δ : V.toAlgebraicWFS.δ = K.δ := rfl
@[simp] lemma toAlgebraicWFS_μ : V.toAlgebraicWFS.μ = V.multiplication := rfl
@[simp] lemma toAlgebraicWFS_Δ : V.toAlgebraicWFS.Δ = V.distributivity := rfl

/-- The assembled AWFS recovers exactly the input first-factor comonad. -/
theorem toAlgebraicWFS_toComonad : V.toAlgebraicWFS.toComonad = K.toComonad := rfl

/-- The assembled AWFS recovers exactly the reconstructed second-factor monad. -/
theorem toAlgebraicWFS_toMonad : V.toAlgebraicWFS.toMonad = V.toMonad := rfl

end VerticalComposition
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
