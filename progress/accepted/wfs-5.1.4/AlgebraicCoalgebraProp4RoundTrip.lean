/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraProp4Distributivity
public import TauCeti.CategoryTheory.MorphismProperty.AlgebraicCoalgebraDoubleCategory

/-!
# The coalgebra-composition round trip in Bourke--Garner Proposition 4

The canonical composition of coalgebras for the algebraic weak factorization system reconstructed
from a vertical coalgebra composition is the original composition.  The comparison uses a common
map into a cofree coalgebra.  Two universal cells are pasted vertically and followed by the
reconstructed multiplication; cofreeness identifies this map with the structure map of the input
composite.  Its middle component is, by the right-unit law, the section of the canonical GKR
composite.

No second algebraic weak factorization system is assumed, and no comonad or monad equality is used
as a premise.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
namespace VerticalComposition.RoundTrip

open CategoryTheory
open FunctorialFactorizationData
open CategoryTheory.MorphismProperty.AlgebraicWFS

universe v u

variable {C : Type u} [Category.{v} C] {ℒ ℛ : MorphismProperty C}
  {F : FunctorialFactorizationData ℒ ℛ} {K : FactorizationComonad F}

/-- View an input exact-arrow coalgebra as an indexed coalgebra for the reconstructed AWFS. -/
@[expose] def toReconstructedCoalgebra (V : VerticalComposition K) {X Y : C} {f : X ⟶ Y}
    (a : CoalgebraOn K f) : CoalgebraArrow V.toAlgebraicWFS X Y where
  hom := f
  str := a.str
  counit := a.counit
  coassoc := a.coassoc

/-- Convert an indexed coalgebra for the reconstructed AWFS back to the input presentation. -/
@[expose] def ofReconstructedCoalgebra (V : VerticalComposition K) {X Y : C}
    (a : CoalgebraArrow V.toAlgebraicWFS X Y) : CoalgebraOn K a.hom where
  str := a.str
  counit := a.counit
  coassoc := a.coassoc

@[simp] lemma toReconstructedCoalgebra_str (V : VerticalComposition K) {X Y : C} {f : X ⟶ Y}
    (a : CoalgebraOn K f) : (toReconstructedCoalgebra V a).str = a.str := rfl

@[simp] lemma ofReconstructedCoalgebra_str (V : VerticalComposition K) {X Y : C}
    (a : CoalgebraArrow V.toAlgebraicWFS X Y) :
    (ofReconstructedCoalgebra V a).str = a.str := rfl

@[simp] theorem ofReconstructedCoalgebra_to (V : VerticalComposition K) {X Y : C} {f : X ⟶ Y}
    (a : CoalgebraOn K f) :
    ofReconstructedCoalgebra V (toReconstructedCoalgebra V a) = a := by
  cases a
  rfl

@[simp] theorem toReconstructedCoalgebra_of (V : VerticalComposition K) {X Y : C}
    (a : CoalgebraArrow V.toAlgebraicWFS X Y) :
    toReconstructedCoalgebra V (ofReconstructedCoalgebra V a) = a := by
  cases a
  rfl

/-- Convert the reconstructed identity with its exact identity-arrow index exposed. -/
@[expose] def ofReconstructedIdentity (V : VerticalComposition K) (X : C) :
    CoalgebraOn K (𝟙 X) :=
  ofReconstructedCoalgebra V (CoalgebraArrow.identityCoalgebra V.toAlgebraicWFS X)

/-- Convert the reconstructed binary composite with its exact composite-arrow index exposed. -/
@[expose] def ofReconstructedComp (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    CoalgebraOn K (f ≫ g) :=
  ofReconstructedCoalgebra V (CoalgebraArrow.comp V.toAlgebraicWFS
    (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b))

/-- Equality of exact-arrow coalgebras is determined by their structure squares. -/
theorem coalgebraOn_ext_str {X Y : C} {f : X ⟶ Y} {a b : CoalgebraOn K f}
    (h : a.str = b.str) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Normalize a raw structure square to the underlying first-factor endofunctor. -/
@[expose] def rawStr {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    Arrow.mk f ⟶ F.lFun.obj (Arrow.mk f) := a.str

lemma rawStr_left {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    (rawStr a).left = 𝟙 X := CoalgebraOn.str_left a

/-- The middle section of a raw coalgebra, with endpoints computed by the factorization. -/
abbrev sectionMap {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    Y ⟶ F.Z.obj (Arrow.mk f) := (rawStr a).right

lemma sectionMap_copoint {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    sectionMap a ≫ F.p.app (Arrow.mk f) = 𝟙 Y :=
  CopointedEndofunctor.Coalgebra.str_right_copoint a.toCopointedCoalgebra

/-- The underlying square of the cofree transpose of `σ`. -/
@[expose] def cofreeSquare {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    Arrow.mk f ⟶ F.lFun.obj q := rawStr a ≫ F.lFun.map σ

/-- The cofree transpose, constructed directly from coassociativity and naturality. -/
@[expose] def cofreeTransposeCell {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    a.toCoalgebra ⟶ (K.toComonad.cofree.obj q) where
  f := cofreeSquare a σ
  h := by
    change rawStr a ≫ F.lFun.map (cofreeSquare a σ) =
      cofreeSquare a σ ≫ K.δ.app q
    calc
      rawStr a ≫ F.lFun.map (cofreeSquare a σ) =
          (rawStr a ≫ F.lFun.map (rawStr a)) ≫ (F.lFun ⋙ F.lFun).map σ := by
        simp only [cofreeSquare, Functor.map_comp, Functor.comp_map, Category.assoc]
      _ = (rawStr a ≫ K.δ.app (Arrow.mk f)) ≫ (F.lFun ⋙ F.lFun).map σ :=
        congrArg (· ≫ (F.lFun ⋙ F.lFun).map σ) a.coassoc.symm
      _ = rawStr a ≫ (K.δ.app (Arrow.mk f) ≫ (F.lFun ⋙ F.lFun).map σ) :=
        Category.assoc _ _ _
      _ = rawStr a ≫ (F.lFun.map σ ≫ K.δ.app q) :=
        congrArg (rawStr a ≫ ·) (K.δ.naturality σ).symm
      _ = cofreeSquare a σ ≫ K.δ.app q := (Category.assoc _ _ _).symm

@[simp] lemma cofreeTransposeCell_f {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    (cofreeTransposeCell a σ).f = cofreeSquare a σ := rfl

/-- Cofreeness computes the counit square of a transpose. -/
lemma cofreeTransposeCell_counit {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    (cofreeTransposeCell a σ).f ≫ K.toComonad.ε.app q = σ := by
  change (rawStr a ≫ F.lFun.map σ) ≫ F.copoint.app q = σ
  rw [Category.assoc, F.copoint.naturality σ, ← Category.assoc]
  have hc : rawStr a ≫ F.copoint.app (Arrow.mk f) = 𝟙 (Arrow.mk f) := a.counit
  rw [hc, Category.id_comp, Functor.id_map]

/-- The cofree transpose with its source identity made explicit in the cell boundary. -/
@[expose] def cofreeCellSquare {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    Arrow.mk f ⟶ F.lFun.obj q :=
  Arrow.homMk σ.left (sectionMap a ≫ F.Z.map σ) (by
    change σ.left ≫ F.i.app q = f ≫ (sectionMap a ≫ F.Z.map σ)
    have h := (cofreeSquare a σ).w
    simp only [cofreeSquare, Arrow.comp_left, Arrow.comp_right, lFun_map_left,
      lFun_map_right, lFun_obj_hom, Arrow.mk_hom] at h
    rw [rawStr_left] at h
    exact (congrArg (· ≫ F.i.app q) (Category.id_comp σ.left)).symm.trans h)

/-- The explicit cell boundary is the underlying square of the cofree transpose. -/
lemma cofreeCellSquare_eq {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    cofreeCellSquare a σ = cofreeSquare a σ := by
  apply Arrow.hom_ext
  · change σ.left = (rawStr a).left ≫ σ.left
    rw [rawStr_left]
    exact (Category.id_comp σ.left).symm
  · rfl

/-- The cofree transpose as an exact-arrow coalgebra cell. -/
theorem cofreeCell {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f)
    {q : Arrow C} (σ : Arrow.mk f ⟶ q) :
    Cell a (CoalgebraOn.cofree K q) (cofreeCellSquare a σ) where
  h := by
    have h := (cofreeTransposeCell a σ).h
    rw [cofreeCellSquare_eq]
    exact h

/-- The ordinary square `(1, g)` from `f` to the composite `f ≫ g`. -/
@[expose] def firstSquare {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Arrow.mk f ⟶ Arrow.mk (f ≫ g) :=
  Arrow.homMk (𝟙 X) g (by simp)

/-- The middle component of the first cofree transpose. -/
@[expose] def firstMiddle {X Y Z : C} {f : X ⟶ Y} (a : CoalgebraOn K f) (g : Y ⟶ Z) :
    Y ⟶ F.Z.obj (Arrow.mk (f ≫ g)) :=
  sectionMap a ≫ F.Z.map (firstSquare f g)

/-- The second ordinary square in the comparison diagram. -/
@[expose] def secondSquare {X Y Z : C} {f : X ⟶ Y} (a : CoalgebraOn K f) (g : Y ⟶ Z) :
    Arrow.mk g ⟶ F.rFun.obj (Arrow.mk (f ≫ g)) := by
  refine Arrow.homMk (firstMiddle a g) (𝟙 Z) ?_
  have hp := F.p.naturality (firstSquare f g)
  change F.Z.map (firstSquare f g) ≫ F.p.app (Arrow.mk (f ≫ g)) =
    F.p.app (Arrow.mk f) ≫ g at hp
  change firstMiddle a g ≫ F.p.app (Arrow.mk (f ≫ g)) = g ≫ 𝟙 Z
  dsimp only [firstMiddle]
  calc
    (sectionMap a ≫ F.Z.map (firstSquare f g)) ≫ F.p.app (Arrow.mk (f ≫ g)) =
        sectionMap a ≫ (F.Z.map (firstSquare f g) ≫ F.p.app (Arrow.mk (f ≫ g))) :=
      Category.assoc _ _ _
    _ = sectionMap a ≫ (F.p.app (Arrow.mk f) ≫ g) := congrArg (sectionMap a ≫ ·) hp
    _ = (sectionMap a ≫ F.p.app (Arrow.mk f)) ≫ g := (Category.assoc _ _ _).symm
    _ = 𝟙 Y ≫ g := congrArg (· ≫ g) (sectionMap_copoint a)
    _ = g := Category.id_comp _
    _ = g ≫ 𝟙 Z := (Category.comp_id _).symm

/-- The middle component of the second cofree transpose. -/
@[expose] def secondMiddle {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    Z ⟶ F.Z.obj (F.rFun.obj (Arrow.mk (f ≫ g))) :=
  sectionMap b ≫ F.Z.map (secondSquare a g)

/-- Vertical pasting of the two universal cells in the comparison diagram. -/
theorem pastingCell (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    Cell (V.comp a b) (composite V (Arrow.mk (f ≫ g)))
      (Cell.verticalCompositeSquare
        (wα := (cofreeCellSquare a (firstSquare f g)).w.symm)
        (wβ := (cofreeCellSquare b (secondSquare a g)).w.symm)) :=
  V.vComp
    (wα := (cofreeCellSquare a (firstSquare f g)).w.symm)
    (wβ := (cofreeCellSquare b (secondSquare a g)).w.symm)
    (cofreeCell a (firstSquare f g)) (cofreeCell b (secondSquare a g))

/-- The common map from the input composite to the cofree coalgebra on the composite arrow. -/
@[expose] noncomputable def comparisonHom (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    (V.comp a b).toCoalgebra ⟶ K.toComonad.cofree.obj (Arrow.mk (f ≫ g)) :=
  (pastingCell V a b).toHom ≫ V.multiplicationHom (Arrow.mk (f ≫ g))

/-- Postcomposing the common comparison with the counit gives the identity square. -/
lemma comparisonHom_counit (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    (comparisonHom V a b).f ≫ K.toComonad.ε.app (Arrow.mk (f ≫ g)) = 𝟙 _ := by
  rw [comparisonHom, comp_multiplicationHom_counit]
  apply Arrow.hom_ext
  · change (𝟙 X) ≫ (𝟙 X) = 𝟙 X
    exact Category.id_comp _
  · have hp := F.p.naturality (secondSquare a g)
    change F.Z.map (secondSquare a g) ≫ F.p.app (F.rFun.obj (Arrow.mk (f ≫ g))) =
      F.p.app (Arrow.mk g) ≫ 𝟙 Z at hp
    change secondMiddle a b ≫ F.p.app (F.rFun.obj (Arrow.mk (f ≫ g))) = 𝟙 Z
    dsimp only [secondMiddle]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => sectionMap b ≫ k) hp).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun k => k ≫ 𝟙 Z) (sectionMap_copoint b)).trans
            (Category.id_comp _))))

/-- The common comparison has the two-step GKR middle component. -/
@[simp] lemma comparisonHom_right (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    (comparisonHom V a b).f.right =
      secondMiddle a b ≫ V.multiplicationRight (Arrow.mk (f ≫ g)) :=
  rfl

/-- The transpose of the identity square is the coalgebra structure map. -/
lemma cofreeTransposeCell_id_f {X Y : C} {f : X ⟶ Y} (a : CoalgebraOn K f) :
    (cofreeTransposeCell a (𝟙 (Arrow.mk f))).f = rawStr a := by
  change rawStr a ≫ F.lFun.map (𝟙 (Arrow.mk f)) = rawStr a
  rw [Functor.map_id, Category.comp_id]

/-- Cofree uniqueness identifies the common comparison with the input structure map. -/
theorem comparisonHom_eq_structure (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    comparisonHom V a b = cofreeTransposeCell (V.comp a b) (𝟙 (Arrow.mk (f ≫ g))) := by
  apply cofree_hom_ext (K := K) (Arrow.mk (f ≫ g))
  rw [comparisonHom_counit, cofreeTransposeCell_counit]
  rfl

/-- Mapping the square `(1,g)` followed by the point and then multiplying collapses by the
right-unit law.  This statement deliberately uses `F.rFun.obj`, not a free-algebra carrier. -/
lemma map_point_multiplication (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} (a : CoalgebraOn K f) (g : Y ⟶ Z) :
    sectionMap a ≫ F.Z.map (firstSquare f g ≫ F.point.app (Arrow.mk (f ≫ g))) ≫
      V.multiplicationRight (Arrow.mk (f ≫ g)) = firstMiddle a g := by
  have hu := congrArg Arrow.Hom.left (V.toAlgebraicWFS.right_unit (Arrow.mk (f ≫ g)))
  change F.Z.map (F.point.app (Arrow.mk (f ≫ g))) ≫
    V.multiplicationRight (Arrow.mk (f ≫ g)) = 𝟙 (F.Z.obj (Arrow.mk (f ≫ g))) at hu
  simp only [F.Z.map_comp, Category.assoc, hu, Category.comp_id, firstMiddle]

/-- The second GKR square agrees with the universal square used in the common comparison. -/
theorem forwardSecondSquare_eq (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    CoalgebraArrow.compSecondSquare V.toAlgebraicWFS
      (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)
      (LiftOperation.freeAlgebra V.toAlgebraicWFS (Arrow.mk (f ≫ g)))
      (F.point.app (Arrow.mk (f ≫ g))) = secondSquare a g := by
  let A := V.toAlgebraicWFS
  let h := Arrow.mk (f ≫ g)
  have hfirst : CoalgebraArrow.compFirstSquare A
      (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)
      (LiftOperation.freeAlgebra A h) (F.point.app h) =
      firstSquare f g ≫ F.point.app h := by
    apply Arrow.hom_ext
    · change F.i.app h = 𝟙 X ≫ F.i.app h
      exact (Category.id_comp _).symm
    · rfl
  apply Arrow.hom_ext
  · change sectionMap a ≫ F.Z.map (CoalgebraArrow.compFirstSquare A
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)
        (LiftOperation.freeAlgebra A h) (F.point.app h)) ≫
        V.multiplicationRight h = firstMiddle a g
    rw [hfirst]
    exact map_point_multiplication V a g
  · rfl

/-- The section of the forward GKR composite is the middle component of the common comparison. -/
lemma inducedComp_section (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    (CoalgebraArrow.comp V.toAlgebraicWFS
      (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)).sectionMap =
      secondMiddle a b ≫ V.multiplicationRight (Arrow.mk (f ≫ g)) := by
  change sectionMap b ≫ F.Z.map (CoalgebraArrow.compSecondSquare V.toAlgebraicWFS
      (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)
      (LiftOperation.freeAlgebra V.toAlgebraicWFS (Arrow.mk (f ≫ g)))
      (F.point.app (Arrow.mk (f ≫ g)))) ≫
      V.multiplicationRight (Arrow.mk (f ≫ g)) = _
  rw [forwardSecondSquare_eq]
  simp only [secondMiddle]
  exact (Category.assoc _ _ _).symm

/-- The forward full coalgebra composite has exactly the input structure square. -/
theorem inducedComp_str_eq_input (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    (CoalgebraArrow.comp V.toAlgebraicWFS
      (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)).str = (V.comp a b).str := by
  have h := comparisonHom_eq_structure V a b
  have hr := congrArg (fun j => j.f.right) h
  rw [comparisonHom_right, cofreeTransposeCell_id_f] at hr
  apply Arrow.hom_ext
  · rw [CoalgebraArrow.str_left, CoalgebraOn.str_left]
  · exact (inducedComp_section V a b).trans hr

/-- The induced full exact-arrow coalgebra composition equals the original composition. -/
theorem inducedComp_eq_input (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    ofReconstructedComp V a b = V.comp a b := by
  apply coalgebraOn_ext_str
  exact inducedComp_str_eq_input V a b

/-- Transporting the input composite agrees with the forward GKR composite. -/
theorem toReconstructedCoalgebra_comp (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    toReconstructedCoalgebra V (V.comp a b) =
      CoalgebraArrow.comp V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b) := by
  have h := congrArg (fun c => toReconstructedCoalgebra V c) (inducedComp_eq_input V a b)
  simp only [ofReconstructedComp] at h
  exact h.symm

/-- Every full coalgebra on an identity arrow has the canonical section. -/
lemma identity_sectionMap {X : C} (a : CoalgebraOn K (𝟙 X)) :
    sectionMap a = F.i.app (Arrow.mk (𝟙 X)) := by
  have h := CopointedEndofunctor.Coalgebra.hom_str_right a.toCopointedCoalgebra
  exact (Category.id_comp _).symm.trans h

/-- The reconstructed identity has exactly the input identity structure square. -/
theorem inducedIdentity_str_eq_input (V : VerticalComposition K) (X : C) :
    (CoalgebraArrow.identityCoalgebra V.toAlgebraicWFS X).str = (V.id X).str := by
  apply Arrow.hom_ext
  · rw [CoalgebraArrow.str_left, CoalgebraOn.str_left]
  · change F.i.app (Arrow.mk (𝟙 X)) = sectionMap (V.id X)
    exact (identity_sectionMap (V.id X)).symm

/-- The reconstructed full identity coalgebra equals the input identity coalgebra. -/
theorem inducedIdentity_eq_input (V : VerticalComposition K) (X : C) :
    ofReconstructedIdentity V X = V.id X := by
  apply coalgebraOn_ext_str
  exact inducedIdentity_str_eq_input V X

/-- Transporting the input identity agrees with the forward identity coalgebra. -/
theorem toReconstructedCoalgebra_identity (V : VerticalComposition K) (X : C) :
    toReconstructedCoalgebra V (V.id X) =
      CoalgebraArrow.identityCoalgebra V.toAlgebraicWFS X := by
  have h := congrArg (fun c => toReconstructedCoalgebra V c) (inducedIdentity_eq_input V X)
  simp only [ofReconstructedIdentity] at h
  exact h.symm

/-- Bundle an input exact-arrow coalgebra as an input vertical arrow. -/
@[expose] def toReconstructedVertical (V : VerticalComposition K) {X Y : C}
    (a : VerticalArrow K X Y) : CoalgebraArrow V.toAlgebraicWFS X Y where
  hom := a.hom
  str := a.coalgebra.str
  counit := a.coalgebra.counit
  coassoc := a.coalgebra.coassoc

/-- Convert a forward indexed coalgebra back to a bundled input vertical arrow. -/
@[expose] def ofReconstructedVertical (V : VerticalComposition K) {X Y : C}
    (a : CoalgebraArrow V.toAlgebraicWFS X Y) : VerticalArrow K X Y :=
  ⟨a.hom, ofReconstructedCoalgebra V a⟩

@[simp] theorem ofReconstructedVertical_to (V : VerticalComposition K) {X Y : C}
    (a : VerticalArrow K X Y) :
    ofReconstructedVertical V (toReconstructedVertical V a) = a := by
  cases a
  rfl

@[simp] theorem toReconstructedVertical_of (V : VerticalComposition K) {X Y : C}
    (a : CoalgebraArrow V.toAlgebraicWFS X Y) :
    toReconstructedVertical V (ofReconstructedVertical V a) = a := by
  cases a
  rfl

/-- The induced composition of bundled vertical arrows, transported back to the input. -/
@[expose] noncomputable def inducedVerticalArrowComp (V : VerticalComposition K)
    {X Y Z : C} (a : VerticalArrow K X Y) (b : VerticalArrow K Y Z) : VerticalArrow K X Z :=
  ofReconstructedVertical V (CoalgebraArrow.comp V.toAlgebraicWFS
    (toReconstructedVertical V a) (toReconstructedVertical V b))

/-- Equality of full bundled vertical composites, including the exact underlying arrow. -/
theorem inducedVerticalArrowComp_eq_input (V : VerticalComposition K)
    {X Y Z : C} (a : VerticalArrow K X Y) (b : VerticalArrow K Y Z) :
    inducedVerticalArrowComp V a b = V.compArrow a b := by
  exact congrArg (fun c => (⟨a.hom ≫ b.hom, c⟩ : VerticalArrow K X Z))
    (inducedComp_eq_input V a.coalgebra b.coalgebra)

/-- Transporting the input bundled composite agrees with the forward GKR composite. -/
theorem toReconstructedVertical_comp (V : VerticalComposition K)
    {X Y Z : C} (a : VerticalArrow K X Y) (b : VerticalArrow K Y Z) :
    toReconstructedVertical V (V.compArrow a b) =
      CoalgebraArrow.comp V.toAlgebraicWFS
        (toReconstructedVertical V a) (toReconstructedVertical V b) := by
  have h := congrArg (fun c => toReconstructedVertical V c)
    (inducedVerticalArrowComp_eq_input V a b)
  simp only [inducedVerticalArrowComp, toReconstructedVertical_of] at h
  exact h.symm

/-- The canonical operation of the transported input composite is the forward two-step operation. -/
theorem ofCoalgebraArrow_input_comp (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g) :
    LiftOperation.ofCoalgebraArrow V.toAlgebraicWFS
      (toReconstructedCoalgebra V (V.comp a b)) =
      CoalgebraArrow.compOperation V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b) := by
  apply LiftOperation.ext
  intro c σ
  change (Arrow.mk (f ≫ g) ⟶ c.A) at σ
  change sectionMap (V.comp a b) ≫ F.Z.map σ ≫
    CoalgebraArrow.algebraRetractionMap V.toAlgebraicWFS c =
      (CoalgebraArrow.compOperation V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)).lift c σ
  have hs : sectionMap (V.comp a b) =
      (CoalgebraArrow.compOperation V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)).sectionMap := by
    have h := congrArg Arrow.Hom.right (inducedComp_str_eq_input V a b)
    exact h.symm
  exact (congrArg (fun k => k ≫ F.Z.map σ ≫
      CoalgebraArrow.algebraRetractionMap V.toAlgebraicWFS c) hs).trans
    (LiftOperation.lift_eq_sectionMap V.toAlgebraicWFS _ c σ).symm

/-- Pointwise form of the lifting-operation round trip. -/
theorem ofCoalgebraArrow_input_comp_lift (V : VerticalComposition K)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (a : CoalgebraOn K f) (b : CoalgebraOn K g)
    (c : V.toAlgebraicWFS.toMonad.Algebra)
    (σ : Arrow.mk (f ≫ g) ⟶ c.A) :
    (LiftOperation.ofCoalgebraArrow V.toAlgebraicWFS
      (toReconstructedCoalgebra V (V.comp a b))).lift c σ =
      (CoalgebraArrow.compOperation V.toAlgebraicWFS
        (toReconstructedCoalgebra V a) (toReconstructedCoalgebra V b)).lift c σ := by
  rw [ofCoalgebraArrow_input_comp]

/-- The complete vertical-composition input induced by the reconstructed AWFS.  Every law is
obtained by rewriting the induced operations to the original ones; no law is a new premise. -/
@[expose] noncomputable def inducedVerticalComposition (V : VerticalComposition K) :
    VerticalComposition K where
  id X := ofReconstructedIdentity V X
  comp a b := ofReconstructedComp V a b
  id_comp a := by
    rw [inducedComp_eq_input, inducedIdentity_eq_input]
    exact V.id_comp a
  comp_id a := by
    rw [inducedComp_eq_input, inducedIdentity_eq_input]
    exact V.comp_id a
  assoc a b c := by
    simp only [inducedComp_eq_input]
    exact V.assoc a b c
  vComp α β := by
    simp only [inducedComp_eq_input]
    exact V.vComp α β
  source a := by
    rw [inducedIdentity_eq_input]
    exact V.source a
  identityMap f := by
    rw [inducedIdentity_eq_input, inducedIdentity_eq_input]
    exact V.identityMap f

/-- Vertical-composition structures agree once their nullary and binary operations agree. -/
theorem verticalComposition_ext {V W : VerticalComposition K}
    (hid : ∀ X, V.id X = W.id X)
    (hcomp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (a : CoalgebraOn K f) (b : CoalgebraOn K g), V.comp a b = W.comp a b) : V = W := by
  cases V with
  | mk id₁ comp₁ id_comp₁ comp_id₁ assoc₁ vComp₁ source₁ identityMap₁ =>
    cases W with
    | mk id₂ comp₂ id_comp₂ comp_id₂ assoc₂ vComp₂ source₂ identityMap₂ =>
      dsimp at hid hcomp
      simp only [VerticalComposition.mk.injEq]
      constructor
      · funext X
        exact hid X
      · funext X Y Z f g a b
        exact hcomp a b

/-- The reconstructed AWFS induces exactly the original full vertical-composition structure. -/
theorem inducedVerticalComposition_eq_input (V : VerticalComposition K) :
    inducedVerticalComposition V = V := by
  apply verticalComposition_ext
  · exact inducedIdentity_eq_input V
  · intro X Y Z f g a b
    exact inducedComp_eq_input V a b

end VerticalComposition.RoundTrip
end CategoryTheory.MorphismProperty.FunctorialFactorizationData.FactorizationComonad
