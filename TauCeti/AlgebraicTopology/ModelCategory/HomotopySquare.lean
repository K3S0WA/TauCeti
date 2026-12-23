/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.Square
public import TauCeti.CategoryTheory.Localization.HomotopyColimits
public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.CategoryTheory.Square

/-!
# Homotopy cocartesian and cartesian commutative squares

A commutative square is an object of `Arrow (Arrow C)`. Its top-left, top-right, bottom-left and
bottom-right corners are respectively `S.left.left`, `S.right.left`, `S.left.right` and
`S.right.right`. The square is homotopy cocartesian when its actual cocone over the span formed by
the first three corners exhibits the bottom-right corner as a homotopy colimit. No pushout is
assumed to exist.

Homotopy cartesian squares are defined by the same accepted universal property in the opposite
category. The opposite square has the original bottom-right corner as its span centre and the
original top-left corner as its cocone vertex. Equivalently, this is the homotopy-limit property of
the actual cospan cone in the original category, transported to the opposite category.

This is ModelCategories §3.2.2 (Cisinski, Definition 2.3.22). The later sufficient condition for
cofibrant pushout squares and the characterization by isomorphic pushout squares are outside the
scope of this file. Identity squares provide witnesses for identity localizations without any
colimit or limit existence assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.MorphismProperty

universe v u vD uD vDJ uDJ

namespace HomotopicalAlgebra.Projective

variable {C : Type u} [Category.{v} C]
  {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]

/-- The span formed by the three nonterminal corners of a commutative square. -/
def squareSpan (S : CommutativeSquare C) : WalkingSpan ⥤ C :=
  span S.hom.left S.left.hom

/-- The cocone of a commutative square, with its bottom-right corner as vertex. -/
def squareCocone (S : CommutativeSquare C) : Cocone (squareSpan S) :=
  PushoutCocone.mk S.right.hom S.hom.right S.hom.w

/-- The cospan formed by the three noninitial corners of a commutative square. -/
def squareCospan (S : CommutativeSquare C) : WalkingCospan ⥤ C :=
  cospan S.right.hom S.hom.right

/-- The cone of a commutative square, with its top-left corner as vertex. -/
def squareCone (S : CommutativeSquare C) : Cone (squareCospan S) :=
  PullbackCone.mk S.hom.left S.left.hom S.hom.w

/-- The commutative square in the opposite category, reversing all four edges. -/
def squareOp (S : CommutativeSquare C) : CommutativeSquare Cᵒᵖ :=
  Square.toArrowArrowFunctor.obj (Square.fromArrowArrowFunctor.obj S).op

/-- The commutative square recovered from a square in the opposite category. -/
def squareUnop (S : CommutativeSquare Cᵒᵖ) : CommutativeSquare C :=
  Square.toArrowArrowFunctor.obj (Square.fromArrowArrowFunctor.obj S).unop

/-- The commutative square all of whose objects and edges are identities at `X`. -/
def squareIdentity (X : C) : CommutativeSquare C :=
  Arrow.mk (Arrow.homMk (𝟙 X) (𝟙 X) (by simp) :
    Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 X))

@[simp] lemma squareSpan_obj_zero (S : CommutativeSquare C) :
    (squareSpan S).obj WalkingSpan.zero = S.left.left := rfl

@[simp] lemma squareSpan_obj_left (S : CommutativeSquare C) :
    (squareSpan S).obj WalkingSpan.left = S.right.left := rfl

@[simp] lemma squareSpan_obj_right (S : CommutativeSquare C) :
    (squareSpan S).obj WalkingSpan.right = S.left.right := rfl

@[simp] lemma squareCocone_pt (S : CommutativeSquare C) :
    (squareCocone S).pt = S.right.right := rfl

@[simp] lemma squareCocone_ι_left (S : CommutativeSquare C) :
    (squareCocone S).ι.app WalkingSpan.left = S.right.hom := rfl

@[simp] lemma squareCocone_ι_right (S : CommutativeSquare C) :
    (squareCocone S).ι.app WalkingSpan.right = S.hom.right := rfl

@[simp] lemma squareCone_pt (S : CommutativeSquare C) :
    (squareCone S).pt = S.left.left := rfl

@[simp] lemma squareCone_π_left (S : CommutativeSquare C) :
    (squareCone S).π.app WalkingCospan.left = S.hom.left := rfl

@[simp] lemma squareCone_π_right (S : CommutativeSquare C) :
    (squareCone S).π.app WalkingCospan.right = S.left.hom := rfl

@[simp] lemma squareOp_hom_left (S : CommutativeSquare C) :
    (squareOp S).hom.left = S.right.hom.op := rfl

@[simp] lemma squareOp_left_hom (S : CommutativeSquare C) :
    (squareOp S).left.hom = S.hom.right.op := rfl

@[simp] lemma squareOp_right_hom (S : CommutativeSquare C) :
    (squareOp S).right.hom = S.hom.left.op := rfl

@[simp] lemma squareOp_hom_right (S : CommutativeSquare C) :
    (squareOp S).hom.right = S.left.hom.op := rfl

@[simp] lemma squareUnop_op (S : CommutativeSquare C) : squareUnop (squareOp S) = S := rfl

@[simp] lemma squareOp_unop (S : CommutativeSquare Cᵒᵖ) : squareOp (squareUnop S) = S := rfl

@[simp] lemma squareOp_identity (X : C) :
    squareOp (squareIdentity X) = squareIdentity (Opposite.op X) := rfl

/-- A square is homotopy cocartesian when its actual span cocone exhibits a homotopy colimit. -/
def IsHomotopyCocartesian (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W] (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization (W.functorCategory WalkingSpan)]
    (S : CommutativeSquare C) : Prop :=
  IsHomotopyColimitCocone W L LJ (squareCocone S)

/-- A square is homotopy cartesian when its opposite square is homotopy cocartesian. -/
def IsHomotopyCartesian (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W] (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
    (S : CommutativeSquare C) : Prop :=
  IsHomotopyCocartesian W.op L.op LJ (squareOp S)

/-- The homotopy-cartesian property is the homotopy-cocartesian property of the opposite square. -/
lemma isHomotopyCartesian_iff_op (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W] (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
    (S : CommutativeSquare C) :
    IsHomotopyCartesian W L LJ S ↔ IsHomotopyCocartesian W.op L.op LJ (squareOp S) :=
  Iff.rfl

/-- Unopposing identifies the homotopy-cartesian and opposite homotopy-cocartesian properties. -/
lemma isHomotopyCartesian_unop_iff (W : MorphismProperty C) (L : C ⥤ D)
    [L.IsLocalization W] (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
    (S : CommutativeSquare Cᵒᵖ) :
    IsHomotopyCartesian W L LJ (squareUnop S) ↔
      IsHomotopyCocartesian W.op L.op LJ S :=
  Iff.rfl

namespace IsHomotopyCocartesian

variable (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
  (LJ : (WalkingSpan ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory WalkingSpan)]
  {S : CommutativeSquare C}

/-- Eliminate a homotopy-cocartesian square into its localized Hom bijections. -/
lemma bijective (h : IsHomotopyCocartesian W L LJ S) (Y : D) :
    Function.Bijective (homotopyColimitMap W L LJ (squareCocone S) (Y := Y)) :=
  IsHomotopyColimitCocone.bijective W L LJ h Y

/-- Construct a homotopy-cocartesian square from its localized Hom bijections. -/
lemma of_bijective
    (h : ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ (squareCocone S) (Y := Y))) :
    IsHomotopyCocartesian W L LJ S :=
  IsHomotopyColimitCocone.of_bijective W L LJ h

/-- The map induced by the homotopy-colimit universal property of a square. -/
def desc (h : IsHomotopyCocartesian W L LJ S) {Y : D}
    (τ : LJ.obj (squareSpan S) ⟶ (homotopyConst W L LJ).obj Y) :
    L.obj S.right.right ⟶ Y :=
  IsHomotopyColimitCocone.desc W L LJ h τ

/-- The induced map has the prescribed localized span-cocone image. -/
lemma desc_spec (h : IsHomotopyCocartesian W L LJ S) {Y : D}
    (τ : LJ.obj (squareSpan S) ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitMap W L LJ (squareCocone S) (desc W L LJ h τ) = τ :=
  IsHomotopyColimitCocone.desc_spec W L LJ h τ

end IsHomotopyCocartesian

namespace IsHomotopyCartesian

variable (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
  (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ) [LJ.IsLocalization ((W.op).functorCategory WalkingSpan)]
  {S : CommutativeSquare C}

/-- Eliminate a homotopy-cartesian square into Hom bijections in the opposite localization. -/
lemma bijective (h : IsHomotopyCartesian W L LJ S) (Y : Dᵒᵖ) :
    Function.Bijective (homotopyColimitMap W.op L.op LJ (squareCocone (squareOp S)) (Y := Y)) :=
  IsHomotopyColimitCocone.bijective W.op L.op LJ h Y

/-- Construct a homotopy-cartesian square from Hom bijections in the opposite localization. -/
lemma of_bijective (h : ∀ Y : Dᵒᵖ,
    Function.Bijective (homotopyColimitMap W.op L.op LJ (squareCocone (squareOp S)) (Y := Y))) :
    IsHomotopyCartesian W L LJ S :=
  IsHomotopyColimitCocone.of_bijective W.op L.op LJ h

/-- The original-category map induced by the opposite homotopy-colimit universal property. -/
def lift (h : IsHomotopyCartesian W L LJ S) {Y : D}
    (τ : LJ.obj (squareSpan (squareOp S)) ⟶
      (homotopyConst W.op L.op LJ).obj (Opposite.op Y)) : Y ⟶ L.obj S.left.left :=
  (IsHomotopyColimitCocone.desc W.op L.op LJ h τ).unop

/-- The opposite of the induced lift has the prescribed localized span-cocone image. -/
lemma lift_spec (h : IsHomotopyCartesian W L LJ S) {Y : D}
    (τ : LJ.obj (squareSpan (squareOp S)) ⟶
      (homotopyConst W.op L.op LJ).obj (Opposite.op Y)) :
    homotopyColimitMap W.op L.op LJ (squareCocone (squareOp S))
      (lift W L LJ h τ).op = τ :=
  IsHomotopyColimitCocone.desc_spec W.op L.op LJ h τ

end IsHomotopyCartesian

section IdentityWitness

local instance identityDiagramIsLocalization :
    (𝟭 (WalkingSpan ⥤ C)).IsLocalization
      ((isomorphisms C).functorCategory WalkingSpan) := by
  rw [functorCategory_isomorphisms]
  infer_instance

/-- Injectivity for the identity-square universal property, by evaluation at the span centre. -/
lemma squareIdentity_homotopyColimitMap_injective (X Y : C) :
    Function.Injective (homotopyColimitMap (isomorphisms C) (𝟭 C)
      (𝟭 (WalkingSpan ⥤ C)) (squareCocone (squareIdentity X)) (Y := Y)) := by
  intro f g hfg
  change X ⟶ Y at f g
  let H := homotopyConst (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ C))
  let e := homotopyConstFac (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ C))
  have he (j : WalkingSpan) : (e.inv.app X).app j ≫ (e.hom.app X).app j = 𝟙 _ := by
    simpa only [NatTrans.comp_app, NatTrans.id_app] using
      NatTrans.congr_app (e.inv_hom_id_app X) j
  have hf := e.hom.naturality f
  have hg := e.hom.naturality g
  have hf' := NatTrans.congr_app hf WalkingSpan.zero
  have hg' := NatTrans.congr_app hg WalkingSpan.zero
  simp only [Functor.comp_map, Functor.id_map, NatTrans.comp_app, Functor.const_map_app] at hf' hg'
  dsimp [squareCocone, squareSpan, squareIdentity] at hf' hg'
  have hfg' := congrArg (fun τ ↦ (τ ≫ e.hom.app Y).app WalkingSpan.zero) hfg
  simp only [homotopyColimitMap, homotopyColimitCoconeι, NatTrans.comp_app,
    Category.assoc] at hfg'
  change (squareCocone (squareIdentity X)).ι.app WalkingSpan.zero ≫
    (e.inv.app X).app WalkingSpan.zero ≫ (H.map f).app WalkingSpan.zero ≫
      (e.hom.app Y).app WalkingSpan.zero =
    (squareCocone (squareIdentity X)).ι.app WalkingSpan.zero ≫
      (e.inv.app X).app WalkingSpan.zero ≫ (H.map g).app WalkingSpan.zero ≫
        (e.hom.app Y).app WalkingSpan.zero at hfg'
  dsimp [squareCocone, squareSpan, squareIdentity, H] at hfg'
  rw [hf', hg'] at hfg'
  simp only [Category.comp_id, Category.id_comp] at hfg'
  rw [reassoc_of% (he WalkingSpan.zero), reassoc_of% (he WalkingSpan.zero)] at hfg'
  simpa [squareCocone, squareIdentity] using hfg'

/-- Surjectivity for the identity-square universal property, using naturality from the centre. -/
lemma squareIdentity_homotopyColimitMap_surjective (X Y : C) :
    Function.Surjective (homotopyColimitMap (isomorphisms C) (𝟭 C)
      (𝟭 (WalkingSpan ⥤ C)) (squareCocone (squareIdentity X)) (Y := Y)) := by
  intro τ
  let H := homotopyConst (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ C))
  let e := homotopyConstFac (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ C))
  have he (j : WalkingSpan) : (e.inv.app X).app j ≫ (e.hom.app X).app j = 𝟙 _ := by
    simpa only [NatTrans.comp_app, NatTrans.id_app] using
      NatTrans.congr_app (e.inv_hom_id_app X) j
  let θ := τ ≫ e.hom.app Y
  let f : X ⟶ Y := θ.app WalkingSpan.zero
  refine ⟨f, ?_⟩
  rw [← cancel_mono (e.hom.app Y)]
  ext j
  simp only [homotopyColimitMap, homotopyColimitCoconeι, NatTrans.comp_app, Category.assoc]
  have hf := NatTrans.congr_app (e.hom.naturality f) j
  simp only [Functor.comp_map, Functor.id_map, NatTrans.comp_app, Functor.const_map_app] at hf
  change (squareCocone (squareIdentity X)).ι.app j ≫ (e.inv.app X).app j ≫
    (H.map f).app j ≫ (e.hom.app Y).app j = θ.app j
  dsimp [squareCocone, squareSpan, squareIdentity] at hf
  dsimp [squareCocone, squareSpan, squareIdentity, H]
  rw [hf, reassoc_of% (he j), Category.id_comp]
  rcases j with (⟨⟩ | ⟨⟨⟩⟩)
  · dsimp
    simp only [Category.id_comp]
    rfl
  · simpa [f, squareSpan, squareIdentity] using (θ.naturality WalkingSpan.Hom.fst).symm
  · simpa [f, squareSpan, squareIdentity] using (θ.naturality WalkingSpan.Hom.snd).symm

/-- Identity squares are homotopy cocartesian for the identity localizations at isomorphisms. -/
theorem squareIdentity_isHomotopyCocartesian_id (X : C) :
    IsHomotopyCocartesian (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ C))
      (squareIdentity X) := by
  apply IsHomotopyColimitCocone.of_bijective
  intro Y
  exact ⟨squareIdentity_homotopyColimitMap_injective X Y,
    squareIdentity_homotopyColimitMap_surjective X Y⟩

/-- Identity squares are homotopy cocartesian for every localization at isomorphisms. -/
theorem squareIdentity_isHomotopyCocartesian
    (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ C) ⥤ DJ)
    [LJ.IsLocalization ((isomorphisms C).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCocartesian (isomorphisms C) L LJ (squareIdentity X) :=
  (squareIdentity_isHomotopyCocartesian_id X).transport (isomorphisms C)
    (𝟭 C) L (𝟭 (WalkingSpan ⥤ C)) LJ (squareCocone (squareIdentity X))

local instance identityOppositeIsLocalization :
    (𝟭 Cᵒᵖ).IsLocalization ((isomorphisms C).op) := by
  rw [op_isomorphisms]
  infer_instance

local instance identityOppositeDiagramIsLocalization :
    (𝟭 (WalkingSpan ⥤ Cᵒᵖ)).IsLocalization
      (((isomorphisms C).op).functorCategory WalkingSpan) := by
  rw [op_isomorphisms, functorCategory_isomorphisms]
  infer_instance

/-- The opposite identity square is a dual homotopy-cartesian witness, with no limit assumed. -/
theorem squareIdentity_isHomotopyCartesian_id (X : C) :
    IsHomotopyCartesian (isomorphisms C) (𝟭 C) (𝟭 (WalkingSpan ⥤ Cᵒᵖ))
      (squareIdentity X) := by
  rw [isHomotopyCartesian_iff_op]
  change IsHomotopyCocartesian (isomorphisms C).op (𝟭 C).op
    (𝟭 (WalkingSpan ⥤ Cᵒᵖ)) (squareIdentity (Opposite.op X))
  change IsHomotopyCocartesian (isomorphisms C).op (𝟭 Cᵒᵖ)
    (𝟭 (WalkingSpan ⥤ Cᵒᵖ)) (squareIdentity (Opposite.op X))
  have h := squareIdentity_isHomotopyCocartesian_id (C := Cᵒᵖ) (Opposite.op X)
  simpa only [← op_isomorphisms C] using h

/-- Identity squares are homotopy cartesian for every localization at isomorphisms. -/
theorem squareIdentity_isHomotopyCartesian
    (L : C ⥤ D) [L.IsLocalization (isomorphisms C)]
    (LJ : (WalkingSpan ⥤ Cᵒᵖ) ⥤ DJ)
    [LJ.IsLocalization (((isomorphisms C).op).functorCategory WalkingSpan)] (X : C) :
    IsHomotopyCartesian (isomorphisms C) L LJ (squareIdentity X) := by
  rw [isHomotopyCartesian_iff_op]
  change IsHomotopyCocartesian (isomorphisms C).op L.op LJ (squareIdentity (Opposite.op X))
  let _ : L.op.IsLocalization (isomorphisms Cᵒᵖ) := by
    rw [← op_isomorphisms C]
    infer_instance
  let _ : LJ.IsLocalization ((isomorphisms Cᵒᵖ).functorCategory WalkingSpan) := by
    rw [← op_isomorphisms C]
    infer_instance
  have h := (squareIdentity_isHomotopyCocartesian_id (C := Cᵒᵖ) (Opposite.op X)).transport
    (isomorphisms Cᵒᵖ) (𝟭 Cᵒᵖ) L.op (𝟭 (WalkingSpan ⥤ Cᵒᵖ)) LJ
    (squareCocone (squareIdentity (Opposite.op X)))
  change IsHomotopyColimitCocone (isomorphisms C).op L.op LJ
    (squareCocone (squareIdentity (Opposite.op X)))
  simpa only [← op_isomorphisms C] using h

end IdentityWitness

end HomotopicalAlgebra.Projective
