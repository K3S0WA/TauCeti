/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Inserter.Iso.Basic
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Accessible iso-inserters

For a regular `κ` and an arbitrary infinite `lam < κ`, the iso-inserter of two `κ`-accessible
functors `P Q : H ⥤ G` is `κ`-accessible when both functors preserve `κ`-presentable objects.
The categories `H` and `G` are `κ`-accessible and have colimits of `lam`-chains, and both functors
preserve those chain colimits. An iso-inserter object is `κ`-presentable exactly when its
underlying object is, and the projection preserves `κ`-filtered colimits, `lam`-chain colimits,
and `κ`-presentable objects.

The construction is the diagonal inverse-pair inserter from `H` to `G × G`, with source
`h ↦ (P h, Q h)` and target `h ↦ (Q h, P h)`. A Boolean joint equifier imposes the two inverse
equations. The explicitly constructed `isoInserterEquivalence` identifies the resulting full
subcategory with `IsoInserter P Q`, compatibly with both underlying projections. Accessibility
and ambient-detected presentability come from `JointEquifierAccessible`; the other conclusions
are transported through the equivalence.

## Main results

* `CategoryTheory.IsoInserterAccessible.isoInserterEquivalence`: the actual
  inverse-pair/joint-equifier equivalence.
* `CategoryTheory.IsoInserterAccessible.isCardinalAccessibleCategory_isoInserter`:
  accessibility.
* `CategoryTheory.IsoInserterAccessible.isCardinalPresentable_isoInserter_iff`:
  presentability detected by the underlying object.
* `CategoryTheory.IsoInserterAccessible.proj_isCardinalAccessible`: filtered-colimit
  preservation by the projection.
* `CategoryTheory.IsoInserterAccessible.proj_preservesColimitsOfShape_ord`: chain-colimit
  preservation by the projection.
* `CategoryTheory.IsoInserterAccessible.proj_preservesCardinalPresentable`: preservation of
  presentable objects by the projection.

## References

* L. Positselski, *Notes on limits of accessible categories*, Remark 5.2, pp. 18--19.
-/

@[expose] public section

namespace CategoryTheory.IsoInserterAccessible

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {H : Type u₁} {G : Type u₂} [Category.{v₁} H] [Category.{v₂} G]
  (P Q : H ⥤ G)

/-- The source functor of the diagonal inverse-pair inserter, `h ↦ (P h, Q h)`. -/
def inversePairSource : H ⥤ G × G := P.prod' Q

/-- The target functor of the diagonal inverse-pair inserter, `h ↦ (Q h, P h)`. -/
def inversePairTarget : H ⥤ G × G := Q.prod' P

@[simp] lemma inversePairSource_obj (X : H) :
    (inversePairSource P Q).obj X = (P.obj X, Q.obj X) := rfl

@[simp] lemma inversePairTarget_obj (X : H) :
    (inversePairTarget P Q).obj X = (Q.obj X, P.obj X) := rfl

@[simp] lemma inversePairSource_map_fst {X Y : H} (f : X ⟶ Y) :
    ((inversePairSource P Q).map f).1 = P.map f := rfl

@[simp] lemma inversePairSource_map_snd {X Y : H} (f : X ⟶ Y) :
    ((inversePairSource P Q).map f).2 = Q.map f := rfl

@[simp] lemma inversePairTarget_map_fst {X Y : H} (f : X ⟶ Y) :
    ((inversePairTarget P Q).map f).1 = Q.map f := rfl

@[simp] lemma inversePairTarget_map_snd {X Y : H} (f : X ⟶ Y) :
    ((inversePairTarget P Q).map f).2 = P.map f := rfl

/-- The endomorphism functor on the inverse-pair inserter whose value is `P h`. -/
def forwardEndo : Inserter (inversePairSource P Q) (inversePairTarget P Q) ⥤ G :=
  Inserter.proj _ _ ⋙ P

/-- The endomorphism functor on the inverse-pair inserter whose value is `Q h`. -/
def backwardEndo : Inserter (inversePairSource P Q) (inversePairTarget P Q) ⥤ G :=
  Inserter.proj _ _ ⋙ Q

@[simp] lemma forwardEndo_obj
    (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    (forwardEndo P Q).obj X = P.obj X.obj := rfl

@[simp] lemma backwardEndo_obj
    (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    (backwardEndo P Q).obj X = Q.obj X.obj := rfl

@[simp] lemma forwardEndo_map {X Y : Inserter (inversePairSource P Q) (inversePairTarget P Q)}
    (f : X ⟶ Y) : (forwardEndo P Q).map f = P.map f.hom := rfl

@[simp] lemma backwardEndo_map {X Y : Inserter (inversePairSource P Q) (inversePairTarget P Q)}
    (f : X ⟶ Y) : (backwardEndo P Q).map f = Q.map f.hom := rfl

/-- The forward structure map of a diagonal inverse-pair inserter object. -/
def forwardArrow (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    P.obj X.obj ⟶ Q.obj X.obj := X.hom.1

/-- The backward structure map of a diagonal inverse-pair inserter object. -/
def backwardArrow (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    Q.obj X.obj ⟶ P.obj X.obj := X.hom.2

@[simp] lemma forwardArrow_eq (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    forwardArrow P Q X = X.hom.1 := rfl

@[simp] lemma backwardArrow_eq (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    backwardArrow P Q X = X.hom.2 := rfl

@[reassoc] lemma hom_comm_fst {X Y : Inserter (inversePairSource P Q) (inversePairTarget P Q)}
    (f : X ⟶ Y) :
    P.map f.hom ≫ forwardArrow P Q Y = forwardArrow P Q X ≫ Q.map f.hom := by
  have h := congrArg _root_.Prod.fst f.comm
  change P.map f.hom ≫ forwardArrow P Q Y = forwardArrow P Q X ≫ Q.map f.hom at h
  exact h

@[reassoc] lemma hom_comm_snd {X Y : Inserter (inversePairSource P Q) (inversePairTarget P Q)}
    (f : X ⟶ Y) :
    Q.map f.hom ≫ backwardArrow P Q Y = backwardArrow P Q X ≫ P.map f.hom := by
  have h := congrArg _root_.Prod.snd f.comm
  change Q.map f.hom ≫ backwardArrow P Q Y = backwardArrow P Q X ≫ P.map f.hom at h
  exact h

/-- The first inverse-pair composite, `θ ≫ θ⁻¹`. -/
def forwardComposite : forwardEndo P Q ⟶ forwardEndo P Q where
  app X := forwardArrow P Q X ≫ backwardArrow P Q X
  naturality := by
    intro X Y f
    simp only [forwardEndo_obj, forwardEndo_map]
    rw [hom_comm_fst_assoc, hom_comm_snd, Category.assoc]

/-- The second inverse-pair composite, `θ⁻¹ ≫ θ`. -/
def backwardComposite : backwardEndo P Q ⟶ backwardEndo P Q where
  app X := backwardArrow P Q X ≫ forwardArrow P Q X
  naturality := by
    intro X Y f
    simp only [backwardEndo_obj, backwardEndo_map]
    rw [hom_comm_snd_assoc, hom_comm_fst, Category.assoc]

@[simp] lemma forwardComposite_app
    (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    (forwardComposite P Q).app X = forwardArrow P Q X ≫ backwardArrow P Q X := rfl

@[simp] lemma backwardComposite_app
    (X : Inserter (inversePairSource P Q) (inversePairTarget P Q)) :
    (backwardComposite P Q).app X = backwardArrow P Q X ≫ forwardArrow P Q X := rfl

/-- The two endomorphism functors indexing the inverse equations. -/
def inversePairEndo : Bool → Inserter (inversePairSource P Q) (inversePairTarget P Q) ⥤ G
  | false => forwardEndo P Q
  | true => backwardEndo P Q

/-- The two composites whose equality with identities defines the inverse-pair property. -/
def inversePairComposite : ∀ b, inversePairEndo P Q b ⟶ inversePairEndo P Q b
  | false => forwardComposite P Q
  | true => backwardComposite P Q

/-- Objects of the inverse-pair inserter on which the two maps are mutually inverse. -/
def inversePairProperty :
    ObjectProperty (Inserter (inversePairSource P Q) (inversePairTarget P Q)) :=
  jointEquifier (inversePairComposite P Q) (fun b => 𝟙 (inversePairEndo P Q b))

/-- The joint-equifier model of the iso-inserter. -/
abbrev InversePairModel := (inversePairProperty P Q).FullSubcategory

/-- Membership in the inverse-pair property is exactly the two inverse equations. -/
lemma mem_inversePairProperty_iff
    {X : Inserter (inversePairSource P Q) (inversePairTarget P Q)} :
    inversePairProperty P Q X ↔
      (forwardArrow P Q X ≫ backwardArrow P Q X = 𝟙 _) ∧
        (backwardArrow P Q X ≫ forwardArrow P Q X = 𝟙 _) := by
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

/-- Forget the inverse equations and regard an inverse pair as an iso-inserter object. -/
def toIsoInserter : InversePairModel P Q ⥤ IsoInserter P Q where
  obj X := {
    obj := X.obj.obj
    iso := {
      hom := forwardArrow P Q X.obj
      inv := backwardArrow P Q X.obj
      hom_inv_id := (mem_inversePairProperty_iff P Q).1 X.property |>.1
      inv_hom_id := (mem_inversePairProperty_iff P Q).1 X.property |>.2 } }
  map f := { hom := f.hom.hom, comm := hom_comm_fst P Q f.hom }
  map_id _ := IsoInserter.hom_ext rfl
  map_comp _ _ := IsoInserter.hom_ext rfl

/-- Regard an iso-inserter object as an inverse pair satisfying the joint equations. -/
def ofIsoInserter : IsoInserter P Q ⥤ InversePairModel P Q where
  obj X := {
    obj := { obj := X.obj, hom := (X.iso.hom, X.iso.inv) }
    property := (mem_inversePairProperty_iff P Q).2 ⟨
      by simpa only [forwardArrow_eq, backwardArrow_eq] using X.iso.hom_inv_id,
      by simpa only [forwardArrow_eq, backwardArrow_eq] using X.iso.inv_hom_id⟩ }
  map f := ObjectProperty.homMk {
    hom := f.hom
    comm := Prod.hom_ext f.comm (IsoInserter.comm_inv f) }
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl

@[simp] lemma toIsoInserter_obj_obj (X : InversePairModel P Q) :
    ((toIsoInserter P Q).obj X).obj = X.obj.obj := rfl

@[simp] lemma ofIsoInserter_obj_obj_obj (X : IsoInserter P Q) :
    ((ofIsoInserter P Q).obj X).obj.obj = X.obj := rfl

/-- The joint-equifier model is equivalent to the canonical iso-inserter. -/
def isoInserterEquivalence : InversePairModel P Q ≌ IsoInserter P Q where
  functor := toIsoInserter P Q
  inverse := ofIsoInserter P Q
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    simp)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    simp)
  functor_unitIso_comp _ := by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- The underlying projection of the joint-equifier model. -/
def inversePairProj : InversePairModel P Q ⥤ H :=
  (inversePairProperty P Q).ι ⋙ Inserter.proj _ _

@[simp] lemma inversePairProj_obj (X : InversePairModel P Q) :
    (inversePairProj P Q).obj X = X.obj.obj := rfl

/-- The model equivalence is compatible with the underlying projection. -/
@[simp] lemma toIsoInserter_comp_proj :
    toIsoInserter P Q ⋙ IsoInserter.proj P Q = inversePairProj P Q := rfl

/-- The inverse model equivalence is also compatible with the underlying projection. -/
@[simp] lemma ofIsoInserter_comp_inversePairProj :
    ofIsoInserter P Q ⋙ inversePairProj P Q = IsoInserter.proj P Q := rfl

/-- The inverse-pair source is `κ`-accessible when both original functors are. -/
instance inversePairSource_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ] :
    (inversePairSource P Q).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_prod' _ _ κ

/-- The inverse-pair target is `κ`-accessible when both original functors are. -/
instance inversePairTarget_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ] :
    (inversePairTarget P Q).IsCardinalAccessible κ :=
  Functor.isCardinalAccessible_prod' _ _ κ

/-- The inverse-pair source preserves ordinal-chain colimits when both original functors do. -/
instance inversePairSource_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairSource P Q) :=
  Functor.preservesColimitsOfShape_prod' _ _ _

/-- The inverse-pair target preserves ordinal-chain colimits when both original functors do. -/
instance inversePairTarget_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairTarget P Q) :=
  Functor.preservesColimitsOfShape_prod' _ _ _

/-- The inverse-pair source preserves `κ`-presentable objects when both original functors do. -/
theorem inversePairSource_preservesCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 ≤ κ) [IsCardinalAccessibleCategory G κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ] :
    (inversePairSource P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply (isCardinalPresentable_prod_iff κ hκ _).2
    exact ⟨Functor.le_inverseImage_isCardinalPresentable P κ X hX,
      Functor.le_inverseImage_isCardinalPresentable Q κ X hX⟩

/-- The inverse-pair target preserves `κ`-presentable objects when both original functors do. -/
theorem inversePairTarget_preservesCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 ≤ κ) [IsCardinalAccessibleCategory G κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ] :
    (inversePairTarget P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    apply (isCardinalPresentable_prod_iff κ hκ _).2
    exact ⟨Functor.le_inverseImage_isCardinalPresentable Q κ X hX,
      Functor.le_inverseImage_isCardinalPresentable P κ X hX⟩

/-- The forward endofunctor preserves ordinal-chain colimits. -/
instance forwardEndo_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [PreservesColimitsOfShape lam.ord.ToType P]
    [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (forwardEndo P Q) := by
  dsimp only [forwardEndo]
  infer_instance

/-- The backward endofunctor preserves ordinal-chain colimits. -/
instance backwardEndo_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [PreservesColimitsOfShape lam.ord.ToType P]
    [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (backwardEndo P Q) := by
  dsimp only [backwardEndo]
  infer_instance

/-- The forward endofunctor is `κ`-accessible when the original functors are. -/
theorem forwardEndo_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory H κ] [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ] :
    (forwardEndo P Q).IsCardinalAccessible κ := by
  dsimp only [forwardEndo]
  infer_instance

/-- The backward endofunctor is `κ`-accessible when the original functors are. -/
theorem backwardEndo_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory H κ] [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ] :
    (backwardEndo P Q).IsCardinalAccessible κ := by
  dsimp only [backwardEndo]
  infer_instance

/-- The diagonal inverse-pair inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_inversePairInserter
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (Inserter (inversePairSource P Q) (inversePairTarget P Q)) κ := by
  let _ := isCardinalAccessibleCategory_prod κ (hlam₀.trans hlamκ.le) (C := G) (D := G)
  let _ := inversePairSource_preservesCardinalPresentable P Q κ (hlam₀.trans hlamκ.le)
  exact Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- The forward endofunctor preserves `κ`-presentable objects under the standing hypotheses. -/
theorem forwardEndo_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (forwardEndo P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    let hκ := hlam₀.trans hlamκ.le
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
    let _ := inversePairSource_preservesCardinalPresentable P Q κ hκ
    have hI := (Inserter.Accessible.isCardinalPresentable_inserter_iff
      κ lam hlam₀ hlamκ X).1 hX
    exact Functor.le_inverseImage_isCardinalPresentable P κ X.obj hI

/-- The backward endofunctor preserves `κ`-presentable objects under the standing hypotheses. -/
theorem backwardEndo_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (backwardEndo P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    let hκ := hlam₀.trans hlamκ.le
    let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
    let _ := inversePairSource_preservesCardinalPresentable P Q κ hκ
    have hI := (Inserter.Accessible.isCardinalPresentable_inserter_iff
      κ lam hlam₀ hlamκ X).1 hX
    exact Functor.le_inverseImage_isCardinalPresentable Q κ X.obj hI

/-- The joint-equifier model is `κ`-accessible by the accepted joint-equifier theorem. -/
theorem isCardinalAccessibleCategory_inversePairModel
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (InversePairModel P Q) κ := by
  let _ := isCardinalAccessibleCategory_inversePairInserter P Q κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo P Q b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible P Q κ)
      (backwardEndo_isCardinalAccessible P Q κ) b
  let _ : ∀ b, (inversePairEndo P Q b).PreservesCardinalPresentable κ := fun b =>
    Bool.rec (forwardEndo_preservesCardinalPresentable P Q κ lam hlam₀ hlamκ)
      (backwardEndo_preservesCardinalPresentable P Q κ lam hlam₀ hlamκ) b
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo P Q b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord P Q lam)
      (backwardEndo_preservesColimitsOfShape_ord P Q lam) b
  exact JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier
    κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ (hlam₀.trans hlamκ.le))
    (inversePairComposite P Q) (fun b => 𝟙 (inversePairEndo P Q b))

/-- Presentability in the joint-equifier model is detected by the underlying object. -/
theorem isCardinalPresentable_inversePairModel_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q]
    (X : InversePairModel P Q) : IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj.obj κ := by
  let hκ := hlam₀.trans hlamκ.le
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
  let _ := inversePairSource_preservesCardinalPresentable P Q κ hκ
  let _ := isCardinalAccessibleCategory_inversePairInserter P Q κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo P Q b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible P Q κ)
      (backwardEndo_isCardinalAccessible P Q κ) b
  let _ : ∀ b, (inversePairEndo P Q b).PreservesCardinalPresentable κ := fun b =>
    Bool.rec (forwardEndo_preservesCardinalPresentable P Q κ lam hlam₀ hlamκ)
      (backwardEndo_preservesCardinalPresentable P Q κ lam hlam₀ hlamκ) b
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo P Q b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord P Q lam)
      (backwardEndo_preservesColimitsOfShape_ord P Q lam) b
  exact (JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff
    κ lam hlam₀ hlamκ (hasCardinalLT_of_finite _ _ hκ) _ _ X).trans
      (Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X.obj)

/-- The iso-inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_isoInserter
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (IsoInserter P Q) κ := by
  let _ := isCardinalAccessibleCategory_inversePairModel P Q κ lam hlam₀ hlamκ
  exact (isoInserterEquivalence P Q).isCardinalAccessibleCategory κ

/-- An iso-inserter object is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_isoInserter_iff
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q]
    (X : IsoInserter P Q) : IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ : (ofIsoInserter P Q).IsEquivalence :=
    (isoInserterEquivalence P Q).isEquivalence_inverse
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((ofIsoInserter P Q).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (ofIsoInserter P Q)).symm
    _ ↔ IsCardinalPresentable ((ofIsoInserter P Q).obj X).obj.obj κ :=
      isCardinalPresentable_inversePairModel_iff P Q κ lam hlam₀ hlamκ _
    _ ↔ IsCardinalPresentable X.obj κ := Iff.rfl

/-- The model projection is `κ`-accessible. -/
theorem inversePairProj_isCardinalAccessible
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (inversePairProj P Q).IsCardinalAccessible κ := by
  let _ := isCardinalAccessibleCategory_inversePairInserter P Q κ lam hlam₀ hlamκ
  let _ : ∀ b, (inversePairEndo P Q b).IsCardinalAccessible κ := fun b =>
    Bool.rec (forwardEndo_isCardinalAccessible P Q κ)
      (backwardEndo_isCardinalAccessible P Q κ) b
  let _ : (inversePairProperty P Q).ι.IsCardinalAccessible κ :=
    JointEquifierAccessible.jointEquifier_ι_isCardinalAccessible κ
      (inversePairComposite P Q) (fun b => 𝟙 (inversePairEndo P Q b))
  dsimp only [inversePairProj]
  infer_instance

/-- The model projection preserves ordinal-chain colimits. -/
theorem inversePairProj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [PreservesColimitsOfShape lam.ord.ToType P]
    [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (inversePairProj P Q) := by
  let _ : ∀ b, PreservesColimitsOfShape lam.ord.ToType (inversePairEndo P Q b) := fun b =>
    Bool.rec (forwardEndo_preservesColimitsOfShape_ord P Q lam)
      (backwardEndo_preservesColimitsOfShape_ord P Q lam) b
  let _ : PreservesColimitsOfShape lam.ord.ToType (inversePairProperty P Q).ι :=
    JointEquifierAccessible.jointEquifier_ι_preservesColimitsOfShape_ord lam
      (inversePairComposite P Q) (fun b => 𝟙 (inversePairEndo P Q b))
  dsimp only [inversePairProj]
  infer_instance

/-- The iso-inserter projection preserves `κ`-filtered colimits. -/
theorem proj_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (IsoInserter.proj P Q).IsCardinalAccessible κ := by
  let _ := inversePairProj_isCardinalAccessible P Q κ lam hlam₀ hlamκ
  let _ : (ofIsoInserter P Q).IsEquivalence :=
    (isoInserterEquivalence P Q).isEquivalence_inverse
  have hcomp : ((isoInserterEquivalence P Q).inverse ⋙
      ((isoInserterEquivalence P Q).functor ⋙ IsoInserter.proj P Q)).IsCardinalAccessible κ := by
    change (ofIsoInserter P Q ⋙
      (toIsoInserter P Q ⋙ IsoInserter.proj P Q)).IsCardinalAccessible κ
    rw [toIsoInserter_comp_proj]
    infer_instance
  let _ := hcomp
  exact Functor.isCardinalAccessible_of_natIso
    ((isoInserterEquivalence P Q).invFunIdAssoc (IsoInserter.proj P Q)) κ

/-- The iso-inserter projection preserves colimits of `lam`-indexed chains. -/
theorem proj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [PreservesColimitsOfShape lam.ord.ToType P]
    [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (IsoInserter.proj P Q) := by
  let _ := inversePairProj_preservesColimitsOfShape_ord P Q lam
  let _ : (ofIsoInserter P Q).IsEquivalence :=
    (isoInserterEquivalence P Q).isEquivalence_inverse
  have hcomp : PreservesColimitsOfShape lam.ord.ToType
      ((isoInserterEquivalence P Q).inverse ⋙
        ((isoInserterEquivalence P Q).functor ⋙ IsoInserter.proj P Q)) := by
    change PreservesColimitsOfShape lam.ord.ToType (ofIsoInserter P Q ⋙
      (toIsoInserter P Q ⋙ IsoInserter.proj P Q))
    rw [toIsoInserter_comp_proj]
    infer_instance
  let _ := hcomp
  exact preservesColimitsOfShape_of_natIso (J := lam.ord.ToType)
    ((isoInserterEquivalence P Q).invFunIdAssoc (IsoInserter.proj P Q))

/-- The iso-inserter projection preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (IsoInserter.proj P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_isoInserter_iff P Q κ lam hlam₀ hlamκ X).1 hX

end CategoryTheory.IsoInserterAccessible
