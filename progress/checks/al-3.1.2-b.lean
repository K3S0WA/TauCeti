/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.IsoInserter.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits

/-!
# Accessible iso-inserters

Under the `(κ, lam)` hypotheses of AccessibleLimits §3.1.1, the iso-inserter of
two `κ`-accessible functors which preserve `κ`-presentable objects is
`κ`-accessible. Its projection detects `κ`-presentability and preserves
`κ`-filtered colimits and colimits of `lam`-chains. The categories `H` and `G`
are `κ`-accessible and have colimits of `lam`-chains, and both functors preserve
those chain colimits. Both functors are also required to preserve
`κ`-presentable objects.

The proof identifies the iso-inserter of `P Q : H ⥤ G` with the categorical
pullback of `P.prod' Q : H ⥤ G × G` and the diagonal `G ⥤ G × G`. An object of
this pullback is `(h, g, (P h, Q h) ≅ (g, g))`, so its two structural
isomorphisms compose to `P h ≅ Q h`. Conversely, `(h, e)` is sent to
`(h, Q h, (e, Iso.refl _))`; this choice makes projection compatibility
definitional and makes the presentability characterization immediate from the
binary-product characterization.
-/

@[expose] public section

namespace CategoryTheory.IsoInserter.Accessible

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

variable {H : Type u₁} {G : Type u₂} [Category.{v₁} H] [Category.{v₂} G]
  (P Q : H ⥤ G)

/-- The diagonal-pullback model of the iso-inserter of `P` and `Q`. -/
abbrev DiagonalModel := CategoricalPullback (P.prod' Q) (Functor.diag G)

/-- Embed an iso-inserter in its diagonal-pullback model, using `Q h` as the auxiliary object. -/
def ofIsoInserter : IsoInserter P Q ⥤ DiagonalModel P Q where
  obj X :=
    { fst := X.obj
      snd := Q.obj X.obj
      iso := Iso.prod X.iso (Iso.refl _) }
  map {X Y} f :=
    { fst := f.hom
      snd := Q.map f.hom
      w := Prod.hom_ext f.comm (by simp) }
  map_id _ := CategoricalPullback.hom_ext rfl (Q.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Q.map_comp _ _)

/-- Forget the auxiliary object of a diagonal-pullback object by composing its two isomorphisms. -/
def toIsoInserter : DiagonalModel P Q ⥤ IsoInserter P Q where
  obj X :=
    { obj := X.fst
      iso := (Prod.fst G G).mapIso X.iso ≪≫ ((Prod.snd G G).mapIso X.iso).symm }
  map {X Y} f :=
    { hom := f.fst
      comm := by
        have h₁ := congrArg _root_.Prod.fst f.w
        have h₂ := congrArg _root_.Prod.snd f.w'
        change P.map f.fst ≫ Y.iso.hom.1 = X.iso.hom.1 ≫ f.snd at h₁
        change f.snd ≫ Y.iso.inv.2 = X.iso.inv.2 ≫ Q.map f.fst at h₂
        change P.map f.fst ≫ (Y.iso.hom.1 ≫ Y.iso.inv.2) =
          (X.iso.hom.1 ≫ X.iso.inv.2) ≫ Q.map f.fst
        rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc] }
  map_id _ := IsoInserter.hom_ext rfl
  map_comp _ _ := IsoInserter.hom_ext rfl

@[simp] lemma ofIsoInserter_obj_fst (X : IsoInserter P Q) :
    ((ofIsoInserter P Q).obj X).fst = X.obj := rfl

@[simp] lemma ofIsoInserter_obj_snd (X : IsoInserter P Q) :
    ((ofIsoInserter P Q).obj X).snd = Q.obj X.obj := rfl

@[simp] lemma toIsoInserter_obj_obj (X : DiagonalModel P Q) :
    ((toIsoInserter P Q).obj X).obj = X.fst := rfl

/-- The embedding into the diagonal model commutes strictly with the first projections. -/
@[simp] lemma ofIsoInserter_comp_π₁ :
    ofIsoInserter P Q ⋙ CategoricalPullback.π₁ (P.prod' Q) (Functor.diag G) = proj P Q := rfl

/-- The inverse comparison is compatible with the underlying-object projection. -/
@[simp] lemma toIsoInserter_comp_proj :
    toIsoInserter P Q ⋙ proj P Q = CategoricalPullback.π₁ (P.prod' Q) (Functor.diag G) := rfl

/-- The unit of the diagonal-pullback comparison. -/
def diagonalUnitIso : 𝟭 (IsoInserter P Q) ≅ ofIsoInserter P Q ⋙ toIsoInserter P Q :=
  NatIso.ofComponents (fun X ↦ IsoInserter.mkIso (Iso.refl X.obj)
    (by simp [ofIsoInserter, toIsoInserter])) (fun _ ↦ IsoInserter.hom_ext (by
      simp [ofIsoInserter, toIsoInserter, IsoInserter.mkIso]))

/-- The counit of the diagonal-pullback comparison. -/
def diagonalCounitIso : toIsoInserter P Q ⋙ ofIsoInserter P Q ≅ 𝟭 (DiagonalModel P Q) :=
  NatIso.ofComponents (fun X ↦ CategoricalPullback.mkIso (Iso.refl X.fst)
    ((Prod.snd G G).mapIso X.iso) (by
      apply Prod.hom_ext
      · dsimp [ofIsoInserter, toIsoInserter, Iso.prod, Iso.trans, Iso.symm]
        simp only [Functor.map_id, Category.id_comp]
        change X.iso.hom.1 = (X.iso.hom.1 ≫ X.iso.inv.2) ≫ X.iso.hom.2
        rw [Category.assoc]
        have h := congrArg _root_.Prod.snd X.iso.inv_hom_id
        change X.iso.inv.2 ≫ X.iso.hom.2 = 𝟙 _ at h
        rw [h]
        simp
      · simp [ofIsoInserter, toIsoInserter])) (fun f ↦
    CategoricalPullback.hom_ext (by simp [ofIsoInserter, toIsoInserter,
        CategoricalPullback.mkIso])
      (congrArg _root_.Prod.snd f.w))

/-- The iso-inserter is equivalent to its diagonal-pullback model. -/
def diagonalEquivalence : IsoInserter P Q ≌ DiagonalModel P Q where
  functor := ofIsoInserter P Q
  inverse := toIsoInserter P Q
  unitIso := diagonalUnitIso P Q
  counitIso := diagonalCounitIso P Q
  functor_unitIso_comp _ := by
    dsimp [diagonalUnitIso, diagonalCounitIso, ofIsoInserter, toIsoInserter,
      IsoInserter.mkIso]
    apply CategoricalPullback.hom_ext <;>
      simp [CategoricalPullback.mkIso, Iso.prod, Iso.trans, Iso.symm]

/-- The diagonal-pullback model is `κ`-accessible under the standing `(κ, lam)` hypotheses. -/
theorem isCardinalAccessibleCategory_diagonalModel (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (DiagonalModel P Q) κ := by
  let hκ := hlam₀.trans hlamκ.le
  let _ := Functor.isCardinalAccessible_prod' P Q κ
  let _ := Functor.preservesColimitsOfShape_prod' P Q lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_diag G lam.ord.ToType
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
  let _ := Functor.preservesCardinalPresentable_prod' P Q κ hκ
  let _ := Functor.preservesCardinalPresentable_diag G κ hκ
  exact CategoricalPullbackAccessible.isCardinalAccessibleCategory_categoricalPullback
    (P.prod' Q) (Functor.diag G) κ lam hlam₀ hlamκ

/-- Under the `(κ, lam)` hypotheses, an iso-inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_isoInserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalAccessibleCategory (IsoInserter P Q) κ := by
  let _ := isCardinalAccessibleCategory_diagonalModel P Q κ lam hlam₀ hlamκ
  exact (diagonalEquivalence P Q).symm.isCardinalAccessibleCategory κ

/-- An iso-inserter object is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_isoInserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : IsoInserter P Q)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let hκ := hlam₀.trans hlamκ.le
  let _ := Functor.isCardinalAccessible_prod' P Q κ
  let _ := Functor.preservesColimitsOfShape_prod' P Q lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_diag G lam.ord.ToType
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
  let _ := Functor.preservesCardinalPresentable_prod' P Q κ hκ
  let _ := Functor.preservesCardinalPresentable_diag G κ hκ
  let _ : (ofIsoInserter P Q).IsEquivalence := (diagonalEquivalence P Q).isEquivalence_functor
  calc
    IsCardinalPresentable X κ ↔ IsCardinalPresentable ((ofIsoInserter P Q).obj X) κ :=
      (isCardinalPresentable_iff_of_isEquivalence X κ (ofIsoInserter P Q)).symm
    _ ↔ IsCardinalPresentable ((ofIsoInserter P Q).obj X).fst κ ∧
        IsCardinalPresentable ((ofIsoInserter P Q).obj X).snd κ :=
      CategoricalPullbackAccessible.isCardinalPresentable_categoricalPullback_iff
        (P.prod' Q) (Functor.diag G) κ lam hlam₀ hlamκ _
    _ ↔ IsCardinalPresentable X.obj κ := by
      constructor
      · exact And.left
      · intro hX
        exact ⟨hX, Functor.le_inverseImage_isCardinalPresentable Q κ X.obj hX⟩

/-- The iso-inserter projection preserves `κ`-filtered colimits. -/
theorem proj_isCardinalAccessible (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (proj P Q).IsCardinalAccessible κ := by
  let hκ := hlam₀.trans hlamκ.le
  let _ := Functor.isCardinalAccessible_prod' P Q κ
  let _ := Functor.preservesColimitsOfShape_prod' P Q lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_diag G lam.ord.ToType
  let _ := isCardinalAccessibleCategory_prod κ hκ (C := G) (D := G)
  let _ := Functor.preservesCardinalPresentable_prod' P Q κ hκ
  let _ := Functor.preservesCardinalPresentable_diag G κ hκ
  let _ := CategoricalPullbackAccessible.π₁_isCardinalAccessible
    (P.prod' Q) (Functor.diag G) κ lam hlam₀ hlamκ
  let _ : (ofIsoInserter P Q).IsEquivalence := (diagonalEquivalence P Q).isEquivalence_functor
  change (ofIsoInserter P Q ⋙
    CategoricalPullback.π₁ (P.prod' Q) (Functor.diag G)).IsCardinalAccessible κ
  infer_instance

/-- The iso-inserter projection preserves colimits of `lam`-indexed chains. -/
theorem proj_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    PreservesColimitsOfShape lam.ord.ToType (proj P Q) := by
  let _ := Functor.preservesColimitsOfShape_prod' P Q lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_diag G lam.ord.ToType
  let _ := CategoricalPullbackAccessible.π₁_preservesColimitsOfShape_ord
    (P.prod' Q) (Functor.diag G) lam
  let _ : (ofIsoInserter P Q).IsEquivalence := (diagonalEquivalence P Q).isEquivalence_functor
  change PreservesColimitsOfShape lam.ord.ToType (ofIsoInserter P Q ⋙
    CategoricalPullback.π₁ (P.prod' Q) (Functor.diag G))
  infer_instance

/-- The iso-inserter projection preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q] :
    (proj P Q).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_isoInserter_iff P Q κ lam hlam₀ hlamκ X).mp hX

/-- The iso-inserter projection reflects `κ`-presentable objects. -/
theorem isCardinalPresentable_of_proj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (X : IsoInserter P Q)
    [IsCardinalAccessibleCategory H κ] [IsCardinalAccessibleCategory G κ]
    [P.IsCardinalAccessible κ] [Q.IsCardinalAccessible κ]
    [P.PreservesCardinalPresentable κ] [Q.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType H] [HasColimitsOfShape lam.ord.ToType G]
    [PreservesColimitsOfShape lam.ord.ToType P] [PreservesColimitsOfShape lam.ord.ToType Q]
    [IsCardinalPresentable X.obj κ] : IsCardinalPresentable X κ :=
  (isCardinalPresentable_isoInserter_iff P Q κ lam hlam₀ hlamκ X).mpr inferInstance

namespace TypeWitness

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The canonical singleton object in the self-iso-inserter of the identity on `Type`. -/
def typePUnit : IsoInserter (𝟭 (Type w)) (𝟭 (Type w)) :=
  (IsoInserter.self (𝟭 (Type w))).obj PUnit

@[simp] lemma typePUnit_obj : (typePUnit.{w}).obj = PUnit := rfl

/-- The singleton witness is `ℵ₁`-presentable, by the general iso-inserter characterization. -/
theorem isCardinalPresentable_typePUnit :
    IsCardinalPresentable (typePUnit.{w}) (Cardinal.aleph.{w} 1) := by
  apply (isCardinalPresentable_isoInserter_iff (𝟭 (Type w)) (𝟭 (Type w))
    (Cardinal.aleph.{w} 1) Cardinal.aleph0 le_rfl Cardinal.aleph0_lt_aleph_one typePUnit).2
  rw [Types.isCardinalPresentable_iff]
  exact (TauCeti.hasCardinalLT_aleph_one_iff PUnit).2 inferInstance

end TypeWitness

end CategoryTheory.IsoInserter.Accessible
