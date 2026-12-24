/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Products.Basic

import TauCeti.CategoryTheory.Presentable.OrdinalChains
import Mathlib.CategoryTheory.Presentable.Uniformization
/-!
# Accessible categorical pullbacks

For a regular `κ` and an arbitrary infinite `lam < κ`, the categorical pullback of two
`κ`-accessible functors is `κ`-accessible when both functors preserve `κ`-presentable objects.
The source and target categories are `κ`-accessible and have colimits of `lam`-chains, and both
functors preserve those chain colimits. Presentability in the pullback is componentwise, and both
projections preserve `κ`-filtered colimits, `lam`-chain colimits, and `κ`-presentable objects.

The construction is the inverse-pair inserter from `A × C` to `B × B`, with source
`(a,c) ↦ (F a, G c)` and target `(a,c) ↦ (G c, F a)`. A Boolean joint equifier imposes the two
inverse equations. The explicitly constructed `categoricalPullbackEquivalence` identifies this
full subcategory with `CategoricalPullback F G`, with both inverse and projection compatibilities.
Accessibility and ambient-detected presentability are supplied directly by
`JointEquifierAccessible`; the other conclusions are transported through the equivalence.

## Main results

* `CategoryTheory.CategoricalPullbackAccessible.categoricalPullbackEquivalence`: the actual
  inverse-pair/joint-equifier equivalence.
* `CategoryTheory.CategoricalPullbackAccessible.isCardinalAccessibleCategory_categoricalPullback`:
  accessibility.
* `CategoryTheory.CategoricalPullbackAccessible.isCardinalPresentable_categoricalPullback_iff`:
  componentwise presentability.
* `CategoryTheory.CategoricalPullbackAccessible.π₁_isCardinalAccessible` and
  `CategoryTheory.CategoricalPullbackAccessible.π₂_isCardinalAccessible`: filtered-colimit
  preservation.
* `CategoryTheory.CategoricalPullbackAccessible.π₁_preservesColimitsOfShape_ord` and
  `CategoryTheory.CategoricalPullbackAccessible.π₂_preservesColimitsOfShape_ord`: chain-colimit
  preservation.
* `CategoryTheory.CategoricalPullbackAccessible.π₁_preservesCardinalPresentable` and
  `CategoryTheory.CategoricalPullbackAccessible.π₂_preservesCardinalPresentable`: preservation of
  presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Corollary 5.1, p. 17.
-/

@[expose] public section

namespace CategoryTheory.CategoricalPullbackAccessible

open CategoryTheory Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- The source functor of the inverse-pair inserter, `(a,c) ↦ (F a, G c)`. -/
def inversePairSource : A × C ⥤ B × B :=
  (Prod.fst A C ⋙ F).prod' (Prod.snd A C ⋙ G)

/-- The target functor of the inverse-pair inserter, `(a,c) ↦ (G c, F a)`. -/
def inversePairTarget : A × C ⥤ B × B :=
  (Prod.snd A C ⋙ G).prod' (Prod.fst A C ⋙ F)

@[simp] lemma inversePairSource_obj (X : A × C) :
    (inversePairSource F G).obj X = (F.obj X.1, G.obj X.2) := rfl

@[simp] lemma inversePairTarget_obj (X : A × C) :
    (inversePairTarget F G).obj X = (G.obj X.2, F.obj X.1) := rfl

@[simp] lemma inversePairSource_map_fst {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairSource F G).map f).1 = F.map f.1 := rfl

@[simp] lemma inversePairSource_map_snd {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairSource F G).map f).2 = G.map f.2 := rfl

@[simp] lemma inversePairTarget_map_fst {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairTarget F G).map f).1 = G.map f.2 := rfl

@[simp] lemma inversePairTarget_map_snd {X Y : A × C} (f : X ⟶ Y) :
    ((inversePairTarget F G).map f).2 = F.map f.1 := rfl

/-- The endomorphism functor on the inverse-pair inserter whose value is `F a`. -/
def forwardEndo : Inserter (inversePairSource F G) (inversePairTarget F G) ⥤ B :=
  Inserter.proj _ _ ⋙ Prod.fst A C ⋙ F

/-- The endomorphism functor on the inverse-pair inserter whose value is `G c`. -/
def backwardEndo : Inserter (inversePairSource F G) (inversePairTarget F G) ⥤ B :=
  Inserter.proj _ _ ⋙ Prod.snd A C ⋙ G

@[simp] lemma forwardEndo_obj
    (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    (forwardEndo F G).obj X = F.obj X.obj.1 := rfl

@[simp] lemma backwardEndo_obj
    (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    (backwardEndo F G).obj X = G.obj X.obj.2 := rfl

@[simp] lemma forwardEndo_map {X Y : Inserter (inversePairSource F G) (inversePairTarget F G)}
    (f : X ⟶ Y) : (forwardEndo F G).map f = F.map f.hom.1 := rfl

@[simp] lemma backwardEndo_map {X Y : Inserter (inversePairSource F G) (inversePairTarget F G)}
    (f : X ⟶ Y) : (backwardEndo F G).map f = G.map f.hom.2 := rfl

/-- The forward structure map of an inverse-pair inserter object. -/
def forwardArrow (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    F.obj X.obj.1 ⟶ G.obj X.obj.2 := X.hom.1

/-- The backward structure map of an inverse-pair inserter object. -/
def backwardArrow (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    G.obj X.obj.2 ⟶ F.obj X.obj.1 := X.hom.2

@[simp] lemma forwardArrow_eq (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    forwardArrow F G X = X.hom.1 := rfl

@[simp] lemma backwardArrow_eq (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    backwardArrow F G X = X.hom.2 := rfl

@[reassoc] lemma hom_comm_fst {X Y : Inserter (inversePairSource F G) (inversePairTarget F G)}
    (f : X ⟶ Y) :
    F.map f.hom.1 ≫ forwardArrow F G Y = forwardArrow F G X ≫ G.map f.hom.2 := by
  have h := congrArg _root_.Prod.fst f.comm
  -- The first component of the inserter compatibility square is the forward square.
  change F.map f.hom.1 ≫ forwardArrow F G Y = forwardArrow F G X ≫ G.map f.hom.2 at h
  exact h

@[reassoc] lemma hom_comm_snd {X Y : Inserter (inversePairSource F G) (inversePairTarget F G)}
    (f : X ⟶ Y) :
    G.map f.hom.2 ≫ backwardArrow F G Y = backwardArrow F G X ≫ F.map f.hom.1 := by
  have h := congrArg _root_.Prod.snd f.comm
  -- The second component of the inserter compatibility square is the backward square.
  change G.map f.hom.2 ≫ backwardArrow F G Y = backwardArrow F G X ≫ F.map f.hom.1 at h
  exact h

/-- The first inverse-pair composite, `θ' ≫ θ''`. -/
def forwardComposite : forwardEndo F G ⟶ forwardEndo F G where
  app X := forwardArrow F G X ≫ backwardArrow F G X
  naturality := by
    intro X Y f
    simp only [forwardEndo_obj, forwardEndo_map]
    rw [hom_comm_fst_assoc, hom_comm_snd, Category.assoc]

/-- The second inverse-pair composite, `θ'' ≫ θ'`. -/
def backwardComposite : backwardEndo F G ⟶ backwardEndo F G where
  app X := backwardArrow F G X ≫ forwardArrow F G X
  naturality := by
    intro X Y f
    simp only [backwardEndo_obj, backwardEndo_map]
    rw [hom_comm_snd_assoc, hom_comm_fst, Category.assoc]

@[simp] lemma forwardComposite_app
    (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    (forwardComposite F G).app X = forwardArrow F G X ≫ backwardArrow F G X := rfl

@[simp] lemma backwardComposite_app
    (X : Inserter (inversePairSource F G) (inversePairTarget F G)) :
    (backwardComposite F G).app X = backwardArrow F G X ≫ forwardArrow F G X := rfl

/-- The two endomorphism functors indexing the inverse equations. -/
def inversePairEndo : Bool → Inserter (inversePairSource F G) (inversePairTarget F G) ⥤ B
  | false => forwardEndo F G
  | true => backwardEndo F G

/-- The two composites whose equality with identities defines the inverse-pair property. -/
def inversePairComposite : ∀ b, inversePairEndo F G b ⟶ inversePairEndo F G b
  | false => forwardComposite F G
  | true => backwardComposite F G

/-- Objects of the inverse-pair inserter on which the two maps are mutually inverse. -/
def inversePairProperty :
    ObjectProperty (Inserter (inversePairSource F G) (inversePairTarget F G)) :=
  jointEquifier (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))

/-- The joint-equifier model of the categorical pullback. -/
abbrev InversePairModel := (inversePairProperty F G).FullSubcategory

/-- Membership in the inverse-pair property is exactly the two inverse equations. -/
lemma mem_inversePairProperty_iff
    {X : Inserter (inversePairSource F G) (inversePairTarget F G)} :
    inversePairProperty F G X ↔
      (forwardArrow F G X ≫ backwardArrow F G X = 𝟙 _) ∧
        (backwardArrow F G X ≫ forwardArrow F G X = 𝟙 _) := by
  simp only [inversePairProperty, mem_jointEquifier_iff]
  constructor
  · intro h
    exact ⟨by
        simpa only [inversePairComposite, inversePairEndo, forwardEndo_obj, inversePairSource_obj,
        inversePairTarget_obj, forwardComposite_app,
        NatTrans.id_app] using h false,
      by simpa only [inversePairComposite, inversePairEndo, backwardEndo_obj, inversePairSource_obj,
        inversePairTarget_obj, backwardComposite_app,
        NatTrans.id_app] using h true⟩
  · rintro ⟨h₀, h₁⟩ b
    cases b
    · simpa only [inversePairComposite, inversePairEndo, forwardEndo_obj, inversePairSource_obj,
        inversePairTarget_obj, forwardComposite_app,
        NatTrans.id_app] using h₀
    · simpa only [inversePairComposite, inversePairEndo, backwardEndo_obj, inversePairSource_obj,
        inversePairTarget_obj, backwardComposite_app,
        NatTrans.id_app] using h₁

/-- Forget the inverse equation and regard an inverse pair as an isomorphism in the categorical
pullback. -/
def toCategoricalPullback : InversePairModel F G ⥤ CategoricalPullback F G where
  obj X := {
    fst := X.obj.obj.1
    snd := X.obj.obj.2
    iso := {
      hom := forwardArrow F G X.obj
      inv := backwardArrow F G X.obj
      hom_inv_id := (mem_inversePairProperty_iff F G).1 X.property |>.1
      inv_hom_id := (mem_inversePairProperty_iff F G).1 X.property |>.2 } }
  map f := {
    fst := f.hom.hom.1
    snd := f.hom.hom.2
    w := hom_comm_fst F G f.hom }
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

/-- Regard a categorical-pullback object as an inverse pair satisfying the joint equations. -/
def ofCategoricalPullback : CategoricalPullback F G ⥤ InversePairModel F G where
  obj X := {
    obj := {
      obj := (X.fst, X.snd)
      hom := (X.iso.hom, X.iso.inv) }
    property := (mem_inversePairProperty_iff F G).2 ⟨
      by simpa only [forwardArrow_eq, backwardArrow_eq] using X.iso.hom_inv_id,
      by simpa only [forwardArrow_eq, backwardArrow_eq] using X.iso.inv_hom_id⟩ }
  map f := ObjectProperty.homMk {
    hom := (f.fst, f.snd)
    comm := Prod.hom_ext f.w f.w' }
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    exact Prod.hom_ext rfl rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    exact Prod.hom_ext rfl rfl

@[simp] lemma toCategoricalPullback_obj_fst (X : InversePairModel F G) :
    ((toCategoricalPullback F G).obj X).fst = X.obj.obj.1 := rfl

@[simp] lemma toCategoricalPullback_obj_snd (X : InversePairModel F G) :
    ((toCategoricalPullback F G).obj X).snd = X.obj.obj.2 := rfl

@[simp] lemma ofCategoricalPullback_obj_obj_fst (X : CategoricalPullback F G) :
    ((ofCategoricalPullback F G).obj X).obj.obj.1 = X.fst := rfl

@[simp] lemma ofCategoricalPullback_obj_obj_snd (X : CategoricalPullback F G) :
    ((ofCategoricalPullback F G).obj X).obj.obj.2 = X.snd := rfl

/-- The joint-equifier model is equivalent to the actual categorical pullback. -/
def categoricalPullbackEquivalence : InversePairModel F G ≌ CategoricalPullback F G where
  functor := toCategoricalPullback F G
  inverse := ofCategoricalPullback F G
  unitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk
    (P := inversePairProperty F G) (X := X)
    (Y := (ofCategoricalPullback F G).obj ((toCategoricalPullback F G).obj X))
    (e := Inserter.mkIso (prod.etaIso X.obj.obj).symm (by
      apply Prod.hom_ext <;>
        simp [inversePairSource, inversePairTarget, toCategoricalPullback,
          ofCategoricalPullback]))) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    apply Prod.hom_ext <;>
      simp [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, prod_comp, Inserter.mkIso,
        prod.etaIso,
        toCategoricalPullback, ofCategoricalPullback])
  counitIso := NatIso.ofComponents (fun X =>
    CategoricalPullback.mkIso (Iso.refl X.fst) (Iso.refl X.snd)) (by
    intro X Y f
    apply CategoricalPullback.hom_ext <;>
      simp [toCategoricalPullback, ofCategoricalPullback, CategoricalPullback.mkIso])
  functor_unitIso_comp _ := by
    apply CategoricalPullback.hom_ext <;>
      simp [toCategoricalPullback, ofCategoricalPullback, CategoricalPullback.mkIso,
        ObjectProperty.isoMk, Inserter.mkIso, prod.etaIso]

/-- The first projection is the joint-equifier inclusion followed by the inserter projection and
the first product projection. -/
@[simp] lemma toCategoricalPullback_comp_π₁ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₁ F G =
      (inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙ Prod.fst A C := rfl

/-- The second projection is the joint-equifier inclusion followed by the inserter projection and
the second product projection. -/
@[simp] lemma toCategoricalPullback_comp_π₂ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₂ F G =
      (inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙ Prod.snd A C := rfl

/-- The first projection is compatible with the inverse functor of the model equivalence. -/
@[simp] lemma ofCategoricalPullback_comp_underlying_fst :
    ofCategoricalPullback F G ⋙ (inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙
      Prod.fst A C = CategoricalPullback.π₁ F G := rfl

/-- The second projection is compatible with the inverse functor of the model equivalence. -/
@[simp] lemma ofCategoricalPullback_comp_underlying_snd :
    ofCategoricalPullback F G ⋙ (inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙
      Prod.snd A C = CategoricalPullback.π₂ F G := rfl

/-- The inverse-pair source is `κ`-accessible when both original functors are. -/
instance inversePairSource_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (inversePairSource F G).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_prod' _ _ κ

/-- The inverse-pair target is `κ`-accessible when both original functors are. -/
instance inversePairTarget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (inversePairTarget F G).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_prod' _ _ κ

/-- The inverse-pair source preserves ordinal-chain colimits when both original functors do. -/
instance inversePairSource_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairSource F G) :=
  Functor.preservesColimitsOfShape_prod' _ _ _

/-- The inverse-pair target preserves ordinal-chain colimits when both original functors do. -/
instance inversePairTarget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairTarget F G) :=
  Functor.preservesColimitsOfShape_prod' _ _ _

/-- The inverse-pair source preserves `κ`-presentable objects when both original functors do.
The infinite bound supplies the cardinality of the two-element product index. -/
theorem inversePairSource_preservesCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 ≤ κ) [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory B κ] [IsCardinalAccessibleCategory C κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] :
    (inversePairSource F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply (isCardinalPresentable_prod_iff κ hκ _).2
    have h := (isCardinalPresentable_prod_iff κ hκ X).1 hX
    exact ⟨Functor.le_inverseImage_isCardinalPresentable F κ X.1 h.1,
      Functor.le_inverseImage_isCardinalPresentable G κ X.2 h.2⟩

/-- The inverse-pair target preserves `κ`-presentable objects when both original functors do. -/
theorem inversePairTarget_preservesCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 ≤ κ) [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory B κ] [IsCardinalAccessibleCategory C κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ] :
    (inversePairTarget F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply (isCardinalPresentable_prod_iff κ hκ _).2
    have h := (isCardinalPresentable_prod_iff κ hκ X).1 hX
    exact ⟨Functor.le_inverseImage_isCardinalPresentable G κ X.2 h.2,
      Functor.le_inverseImage_isCardinalPresentable F κ X.1 h.1⟩

/-- The forward endofunctor preserves ordinal-chain colimits. -/
instance forwardEndo_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (forwardEndo F G) := by
  -- This is the composite of the inserter, product, and original-functor instances.
  dsimp only [forwardEndo]
  infer_instance

/-- The backward endofunctor preserves ordinal-chain colimits. -/
instance backwardEndo_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (backwardEndo F G) := by
  -- This is the composite of the inserter, product, and original-functor instances.
  dsimp only [backwardEndo]
  infer_instance

/-- The forward endofunctor is `κ`-accessible when `A` and `C` are accessible. The `(κ, lam)`
arguments are used only to obtain `Cardinal.aleph0 ≤ κ`; no chain hypotheses are needed. -/
theorem forwardEndo_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (forwardEndo F G).IsCardinalAccessible κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := A) (D := C)
  -- The instances are exactly composition of the three accessible functors.
  dsimp only [forwardEndo]
  infer_instance

/-- The backward endofunctor is `κ`-accessible when `A` and `C` are accessible. The `(κ, lam)`
arguments are used only to obtain `Cardinal.aleph0 ≤ κ`; no chain hypotheses are needed. -/
theorem backwardEndo_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] :
    (backwardEndo F G).IsCardinalAccessible κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := A) (D := C)
  -- The instances are exactly composition of the three accessible functors.
  dsimp only [backwardEndo]
  infer_instance

/-- The inverse-pair inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_inversePairInserter
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (Inserter (inversePairSource F G) (inversePairTarget F G)) κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := A) (D := C)
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := B) (D := B)
  let _ := inversePairSource_preservesCardinalPresentable F G κ (hlam₀.trans hlamκ.le)
  exact Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- The forward endofunctor preserves `κ`-presentable objects under the standing hypotheses. -/
theorem forwardEndo_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (forwardEndo F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    let hκ := hlam₀.trans hlamκ.le
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := A) (D := C)
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := B) (D := B)
    let _ := inversePairSource_preservesCardinalPresentable F G κ hκ
    have hI := (Inserter.Accessible.isCardinalPresentable_inserter_iff
      κ lam hlam₀ hlamκ X).1 hX
    have hP := (isCardinalPresentable_prod_iff κ hκ X.obj).1 hI
    exact Functor.le_inverseImage_isCardinalPresentable F κ X.obj.1 hP.1

/-- The backward endofunctor preserves `κ`-presentable objects under the standing hypotheses. -/
theorem backwardEndo_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (backwardEndo F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    let hκ := hlam₀.trans hlamκ.le
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := A) (D := C)
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := B) (D := B)
    let _ := inversePairSource_preservesCardinalPresentable F G κ hκ
    have hI := (Inserter.Accessible.isCardinalPresentable_inserter_iff
      κ lam hlam₀ hlamκ X).1 hX
    have hP := (isCardinalPresentable_prod_iff κ hκ X.obj).1 hI
    exact Functor.le_inverseImage_isCardinalPresentable G κ X.obj.2 hP.2

/-- The joint-equifier model is `κ`-accessible by the accepted joint-equifier theorem. -/
theorem isCardinalAccessibleCategory_inversePairModel
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (InversePairModel F G) κ := by
  let _ := isCardinalAccessibleCategory_inversePairInserter F G κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo F G b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ)
      (backwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ) b
  let _ : ∀ b, (inversePairEndo F G b).PreservesCardinalPresentable κ := fun b =>
    Bool.rec (forwardEndo_preservesCardinalPresentable F G κ lam hlam₀ hlamκ)
      (backwardEndo_preservesCardinalPresentable F G κ lam hlam₀ hlamκ) b
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo F G b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord F G lam)
      (backwardEndo_preservesColimitsOfShape_ord F G lam) b
  exact JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier
    κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le))
    (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))

/-- Presentability in the joint-equifier model is detected componentwise. -/
theorem isCardinalPresentable_inversePairModel_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : InversePairModel F G) : IsCardinalPresentable X κ ↔
      IsCardinalPresentable X.obj.obj.1 κ ∧ IsCardinalPresentable X.obj.obj.2 κ := by
  let hκ := hlam₀.trans hlamκ.le
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := A) (D := C)
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := B) (D := B)
  let _ := inversePairSource_preservesCardinalPresentable F G κ hκ
  let _ := isCardinalAccessibleCategory_inversePairInserter F G κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo F G b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ)
      (backwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ) b
  let _ : ∀ b, (inversePairEndo F G b).PreservesCardinalPresentable κ := fun b =>
    Bool.rec (forwardEndo_preservesCardinalPresentable F G κ lam hlam₀ hlamκ)
      (backwardEndo_preservesCardinalPresentable F G κ lam hlam₀ hlamκ) b
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo F G b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord F G lam)
      (backwardEndo_preservesColimitsOfShape_ord F G lam) b
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ :=
      JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff
        κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ hκ) _ _ X
    _ ↔ IsCardinalPresentable X.obj.obj κ :=
      Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj
    _ ↔ IsCardinalPresentable X.obj.obj.1 κ ∧ IsCardinalPresentable X.obj.obj.2 κ :=
      isCardinalPresentable_prod_iff κ hκ X.obj.obj

/-- The categorical pullback is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_categoricalPullback
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    IsCardinalAccessibleCategory (CategoricalPullback F G) κ := by
  let _ := isCardinalAccessibleCategory_inversePairModel F G κ lam hlam₀ hlamκ
  exact (categoricalPullbackEquivalence F G).isCardinalAccessibleCategory κ

/-- A categorical-pullback object is `κ`-presentable exactly when both components are. -/
theorem isCardinalPresentable_categoricalPullback_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (X : CategoricalPullback F G) : IsCardinalPresentable X κ ↔
      IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ := by
  let _ : (ofCategoricalPullback F G).IsEquivalence :=
    (categoricalPullbackEquivalence F G).isEquivalence_inverse
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((ofCategoricalPullback F G).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (ofCategoricalPullback F G)).symm
    _ ↔ IsCardinalPresentable ((ofCategoricalPullback F G).obj X).obj.obj.1 κ ∧
        IsCardinalPresentable ((ofCategoricalPullback F G).obj X).obj.obj.2 κ :=
      isCardinalPresentable_inversePairModel_iff F G κ lam hlam₀ hlamκ _
    _ ↔ IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ := Iff.rfl

/-- The first underlying projection of the joint-equifier model is `κ`-accessible. -/
theorem inversePairModel_fst_isCardinalAccessible
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙
      Prod.fst A C).IsCardinalAccessible κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := A) (D := C)
  let _ := isCardinalAccessibleCategory_inversePairInserter F G κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo F G b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ)
      (backwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ) b
  let _ : (inversePairProperty F G).ι.IsCardinalAccessible κ :=
    JointEquifierAccessible.jointEquifier_ι_isCardinalAccessible κ
      (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))
  infer_instance

/-- The second underlying projection of the joint-equifier model is `κ`-accessible. -/
theorem inversePairModel_snd_isCardinalAccessible
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    ((inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙
      Prod.snd A C).IsCardinalAccessible κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := A) (D := C)
  let _ := isCardinalAccessibleCategory_inversePairInserter F G κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo F G b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ)
      (backwardEndo_isCardinalAccessible F G κ lam hlam₀ hlamκ) b
  let _ : (inversePairProperty F G).ι.IsCardinalAccessible κ :=
    JointEquifierAccessible.jointEquifier_ι_isCardinalAccessible κ
      (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))
  infer_instance

/-- The first underlying projection of the model preserves ordinal-chain colimits. -/
theorem inversePairModel_fst_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType
      ((inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙ Prod.fst A C) := by
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo F G b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord F G lam)
      (backwardEndo_preservesColimitsOfShape_ord F G lam) b
  let _ : PreservesColimitsOfShape lam.ord.ToType (inversePairProperty F G).ι :=
    JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape_ord lam
      (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))
  infer_instance

/-- The second underlying projection of the model preserves ordinal-chain colimits. -/
theorem inversePairModel_snd_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType
      ((inversePairProperty F G).ι ⋙ Inserter.proj _ _ ⋙ Prod.snd A C) := by
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo F G b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord F G lam)
      (backwardEndo_preservesColimitsOfShape_ord F G lam) b
  let _ : PreservesColimitsOfShape lam.ord.ToType (inversePairProperty F G).ι :=
    JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape_ord lam
      (inversePairComposite F G) (fun b => 𝟙 (inversePairEndo F G b))
  infer_instance

/-- The first categorical-pullback projection is `κ`-accessible. -/
theorem π₁_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₁ F G).IsCardinalAccessible κ := by
  let _ := inversePairModel_fst_isCardinalAccessible F G κ lam hlam₀ hlamκ
  let _ : (ofCategoricalPullback F G).IsEquivalence :=
    (categoricalPullbackEquivalence F G).isEquivalence_inverse
  have hcomp : ((categoricalPullbackEquivalence F G).inverse ⋙
      ((categoricalPullbackEquivalence F G).functor ⋙
        CategoricalPullback.π₁ F G)).IsCardinalAccessible κ := by
    -- The fields are definitionally the two explicit model functors.
    change (ofCategoricalPullback F G ⋙
      (toCategoricalPullback F G ⋙ CategoricalPullback.π₁ F G)).IsCardinalAccessible κ
    rw [toCategoricalPullback_comp_π₁]
    infer_instance
  let _ := hcomp
  exact Functor.isCardinalAccessible_of_natIso
    ((categoricalPullbackEquivalence F G).invFunIdAssoc (CategoricalPullback.π₁ F G)) κ

/-- The second categorical-pullback projection is `κ`-accessible. -/
theorem π₂_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₂ F G).IsCardinalAccessible κ := by
  let _ := inversePairModel_snd_isCardinalAccessible F G κ lam hlam₀ hlamκ
  let _ : (ofCategoricalPullback F G).IsEquivalence :=
    (categoricalPullbackEquivalence F G).isEquivalence_inverse
  have hcomp : ((categoricalPullbackEquivalence F G).inverse ⋙
      ((categoricalPullbackEquivalence F G).functor ⋙
        CategoricalPullback.π₂ F G)).IsCardinalAccessible κ := by
    -- The fields are definitionally the two explicit model functors.
    change (ofCategoricalPullback F G ⋙
      (toCategoricalPullback F G ⋙ CategoricalPullback.π₂ F G)).IsCardinalAccessible κ
    rw [toCategoricalPullback_comp_π₂]
    infer_instance
  let _ := hcomp
  exact Functor.isCardinalAccessible_of_natIso
    ((categoricalPullbackEquivalence F G).invFunIdAssoc (CategoricalPullback.π₂ F G)) κ

/-- The first categorical-pullback projection preserves ordinal-chain colimits. -/
theorem π₁_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (CategoricalPullback.π₁ F G) := by
  let _ := inversePairModel_fst_preservesColimitsOfShape_ord F G lam
  let _ : (ofCategoricalPullback F G).IsEquivalence :=
    (categoricalPullbackEquivalence F G).isEquivalence_inverse
  have hcomp : PreservesColimitsOfShape lam.ord.ToType
      ((categoricalPullbackEquivalence F G).inverse ⋙
        ((categoricalPullbackEquivalence F G).functor ⋙ CategoricalPullback.π₁ F G)) := by
    -- The fields are definitionally the two explicit model functors.
    change PreservesColimitsOfShape lam.ord.ToType (ofCategoricalPullback F G ⋙
      (toCategoricalPullback F G ⋙ CategoricalPullback.π₁ F G))
    rw [toCategoricalPullback_comp_π₁]
    infer_instance
  let _ := hcomp
  exact preservesColimitsOfShape_of_natIso (J := lam.ord.ToType)
    ((categoricalPullbackEquivalence F G).invFunIdAssoc (CategoricalPullback.π₁ F G))

/-- The second categorical-pullback projection preserves ordinal-chain colimits. -/
theorem π₂_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    PreservesColimitsOfShape lam.ord.ToType (CategoricalPullback.π₂ F G) := by
  let _ := inversePairModel_snd_preservesColimitsOfShape_ord F G lam
  let _ : (ofCategoricalPullback F G).IsEquivalence :=
    (categoricalPullbackEquivalence F G).isEquivalence_inverse
  have hcomp : PreservesColimitsOfShape lam.ord.ToType
      ((categoricalPullbackEquivalence F G).inverse ⋙
        ((categoricalPullbackEquivalence F G).functor ⋙ CategoricalPullback.π₂ F G)) := by
    -- The fields are definitionally the two explicit model functors.
    change PreservesColimitsOfShape lam.ord.ToType (ofCategoricalPullback F G ⋙
      (toCategoricalPullback F G ⋙ CategoricalPullback.π₂ F G))
    rw [toCategoricalPullback_comp_π₂]
    infer_instance
  let _ := hcomp
  exact preservesColimitsOfShape_of_natIso (J := lam.ord.ToType)
    ((categoricalPullbackEquivalence F G).invFunIdAssoc (CategoricalPullback.π₂ F G))

/-- The first categorical-pullback projection preserves `κ`-presentable objects. -/
theorem π₁_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₁ F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    ((isCardinalPresentable_categoricalPullback_iff F G κ lam hlam₀ hlamκ X).1 hX).1

/-- The second categorical-pullback projection preserves `κ`-presentable objects. -/
theorem π₂_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory A κ] [IsCardinalAccessibleCategory B κ]
    [IsCardinalAccessibleCategory C κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [G.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType A] [HasColimitsOfShape lam.ord.ToType B]
    [HasColimitsOfShape lam.ord.ToType C]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G] :
    (CategoricalPullback.π₂ F G).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    ((isCardinalPresentable_categoricalPullback_iff F G κ lam hlam₀ hlamκ X).1 hX).2

/-- **AccessibleLimits §6.1.1**: the actual categorical pullback, or pseudopullback,
of accessible functors between accessible categories is accessible. -/
theorem isAccessibleCategory_categoricalPullback
    [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B]
    [IsAccessibleCategory.{w} C] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (CategoricalPullback F G) := by
  obtain ⟨μF, _, hAF, hBF, hF, hPF⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => F)
  obtain ⟨μG, _, hCG, hBG, hG, hPG⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => G)
  have := hAF; have := hBF; have := hCG; have := hBG
  have := hF 0; have := hG 0; have := hPF 0; have := hPG 0
  obtain ⟨lam, _, hFlam, hGlam⟩ := Cardinal.SharplyLT.exists_of_pair μF μG
  have := hFlam.isCardinalAccessibleCategory A
  have := hFlam.isCardinalAccessibleCategory B
  have := hGlam.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFlam.le
  have := Functor.isCardinalAccessible_of_le G hGlam.le
  let _ : HasColimitsOfShape lam.ord.ToType A :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).1 A
  let _ : HasColimitsOfShape lam.ord.ToType B :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₂, v₁, w, u₂, u₁, w}
      lam lam le_rfl).1 B
  let _ : HasColimitsOfShape lam.ord.ToType C :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).1 C
  let _ : PreservesColimitsOfShape lam.ord.ToType F :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).2 F).2
  let _ : PreservesColimitsOfShape lam.ord.ToType G :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).2 G).2
  obtain ⟨κ, _, hlamκ, -⟩ := Cardinal.SharplyLT.exists_of_pair lam lam
  let hFκ := hFlam.trans hlamκ
  let hGκ := hGlam.trans hlamκ
  have := hFκ.isCardinalAccessibleCategory A; have := hFκ.isCardinalAccessibleCategory B
  have := hGκ.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFκ.le
  have := Functor.isCardinalAccessible_of_le G hGκ.le
  let _ : F.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux F hFκ (fun X hX =>
      isCardinalPresentable_monotone _ hFκ.le _
        (Functor.le_inverseImage_isCardinalPresentable F μF X hX))
  let _ : G.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux G hGκ (fun X hX =>
      isCardinalPresentable_monotone _ hGκ.le _
        (Functor.le_inverseImage_isCardinalPresentable G μG X hX))
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_categoricalPullback F G κ lam
    (Cardinal.IsRegular.aleph0_le (Fact.out : lam.IsRegular)) hlamκ.lt⟩

/-- The first projection of the categorical pullback is accessible. -/
theorem π₁_isAccessible
    [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B]
    [IsAccessibleCategory.{w} C] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (CategoricalPullback.π₁ F G).IsAccessible.{w} := by
  obtain ⟨μF, _, hAF, hBF, hF, hPF⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => F)
  obtain ⟨μG, _, hCG, hBG, hG, hPG⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => G)
  have := hAF; have := hBF; have := hCG; have := hBG
  have := hF 0; have := hG 0; have := hPF 0; have := hPG 0
  obtain ⟨lam, _, hFlam, hGlam⟩ := Cardinal.SharplyLT.exists_of_pair μF μG
  have := hFlam.isCardinalAccessibleCategory A
  have := hFlam.isCardinalAccessibleCategory B
  have := hGlam.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFlam.le
  have := Functor.isCardinalAccessible_of_le G hGlam.le
  let _ : HasColimitsOfShape lam.ord.ToType A :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).1 A
  let _ : HasColimitsOfShape lam.ord.ToType B :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₂, v₁, w, u₂, u₁, w}
      lam lam le_rfl).1 B
  let _ : HasColimitsOfShape lam.ord.ToType C :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).1 C
  let _ : PreservesColimitsOfShape lam.ord.ToType F :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).2 F).2
  let _ : PreservesColimitsOfShape lam.ord.ToType G :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).2 G).2
  obtain ⟨κ, _, hlamκ, -⟩ := Cardinal.SharplyLT.exists_of_pair lam lam
  let hFκ := hFlam.trans hlamκ
  let hGκ := hGlam.trans hlamκ
  have := hFκ.isCardinalAccessibleCategory A; have := hFκ.isCardinalAccessibleCategory B
  have := hGκ.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFκ.le
  have := Functor.isCardinalAccessible_of_le G hGκ.le
  let _ : F.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux F hFκ (fun X hX =>
      isCardinalPresentable_monotone _ hFκ.le _
        (Functor.le_inverseImage_isCardinalPresentable F μF X hX))
  let _ : G.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux G hGκ (fun X hX =>
      isCardinalPresentable_monotone _ hGκ.le _
        (Functor.le_inverseImage_isCardinalPresentable G μG X hX))
  let _ := π₁_isCardinalAccessible F G κ lam
    (Cardinal.IsRegular.aleph0_le (Fact.out : lam.IsRegular)) hlamκ.lt
  exact Functor.isAccessible_of_isCardinalAccessible (CategoricalPullback.π₁ F G) κ

/-- The second projection of the categorical pullback is accessible. -/
theorem π₂_isAccessible
    [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B]
    [IsAccessibleCategory.{w} C] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (CategoricalPullback.π₂ F G).IsAccessible.{w} := by
  obtain ⟨μF, _, hAF, hBF, hF, hPF⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => F)
  obtain ⟨μG, _, hCG, hBG, hG, hPG⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (fun _ : Fin 1 => G)
  have := hAF; have := hBF; have := hCG; have := hBG
  have := hF 0; have := hG 0; have := hPF 0; have := hPG 0
  obtain ⟨lam, _, hFlam, hGlam⟩ := Cardinal.SharplyLT.exists_of_pair μF μG
  have := hFlam.isCardinalAccessibleCategory A
  have := hFlam.isCardinalAccessibleCategory B
  have := hGlam.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFlam.le
  have := Functor.isCardinalAccessible_of_le G hGlam.le
  let _ : HasColimitsOfShape lam.ord.ToType A :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).1 A
  let _ : HasColimitsOfShape lam.ord.ToType B :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₂, v₁, w, u₂, u₁, w}
      lam lam le_rfl).1 B
  let _ : HasColimitsOfShape lam.ord.ToType C :=
    (hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).1 C
  let _ : PreservesColimitsOfShape lam.ord.ToType F :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₁, v₂, w, u₁, u₂, w}
      lam lam le_rfl).2 F).2
  let _ : PreservesColimitsOfShape lam.ord.ToType G :=
    ((hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape.{w, v₃, v₂, w, u₃, u₂, w}
      lam lam le_rfl).2 G).2
  obtain ⟨κ, _, hlamκ, -⟩ := Cardinal.SharplyLT.exists_of_pair lam lam
  let hFκ := hFlam.trans hlamκ
  let hGκ := hGlam.trans hlamκ
  have := hFκ.isCardinalAccessibleCategory A; have := hFκ.isCardinalAccessibleCategory B
  have := hGκ.isCardinalAccessibleCategory C
  have := Functor.isCardinalAccessible_of_le F hFκ.le
  have := Functor.isCardinalAccessible_of_le G hGκ.le
  let _ : F.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux F hFκ (fun X hX =>
      isCardinalPresentable_monotone _ hFκ.le _
        (Functor.le_inverseImage_isCardinalPresentable F μF X hX))
  let _ : G.PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux G hGκ (fun X hX =>
      isCardinalPresentable_monotone _ hGκ.le _
        (Functor.le_inverseImage_isCardinalPresentable G μG X hX))
  let _ := π₂_isCardinalAccessible F G κ lam
    (Cardinal.IsRegular.aleph0_le (Fact.out : lam.IsRegular)) hlamκ.lt
  exact Functor.isAccessible_of_isCardinalAccessible (CategoricalPullback.π₂ F G) κ

end CategoryTheory.CategoricalPullbackAccessible
