/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleFactorization
public import TauCeti.CategoryTheory.Presentable.AccessibleIntersection
public import TauCeti.CategoryTheory.Presentable.TypeSurjections
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Accessible morphism classes in combinatorial model categories

For an arrow `i : A ⟶ B`, the lifting comparison sends a map `B ⟶ X` to the compatible pair
consisting of its composite with `p : X ⟶ Y` and its restriction to `A`. Its target is the
pointwise pullback of hom-functors. Surjectivity of this comparison is exactly the right lifting
property of `p` against `i`.

When `A` and `B` are presentable, the source and target of the comparison are accessible. Pulling
back surjective arrows of types therefore presents the right-lifting class of one arrow as an
accessible, accessibly embedded full subcategory. Small intersections handle small right-lifting
classes, including fibrations and trivial fibrations in a combinatorial model category. The
second factor of an accessible trivial-cofibration/fibration factorization detects weak
equivalences, so the same preimage theorem applies to them.

## References

* J. Lurie, *Higher topos theory*, Corollary A.2.6.8.
* L. Positselski, *Notes on limits of accessible categories*, §6.2.
-/

public section

namespace CategoryTheory.Arrow

open CategoryTheory Limits Opposite

universe w u

variable {C : Type u} [Category.{w} C]

/-- The source `Hom(B, X)` of the lifting comparison for `i : A ⟶ B` and `p : X ⟶ Y`. -/
private def liftingSource (i : Arrow C) : Arrow C ⥤ Type w :=
  leftFunc ⋙ coyoneda.obj (op i.right)

/-- The target of the lifting comparison: compatible pairs in
`Hom(B, Y) ×_{Hom(A, Y)} Hom(A, X)`. -/
private def liftingTarget (i : Arrow C) : Arrow C ⥤ Type w where
  obj p := Types.PullbackObj
    ((CategoryTheory.Functor.whiskerLeft rightFunc (coyoneda.map i.hom.op)).app p)
    ((CategoryTheory.Functor.whiskerRight leftToRight (coyoneda.obj (op i.left))).app p)
  map {p p'} q := ↾fun x ↦
    ⟨⟨x.val.1 ≫ q.right, x.val.2 ≫ q.left⟩, by
      -- Evaluate the two hom-functor maps on the compatible pair.
      change i.hom ≫ (x.val.1 ≫ q.right) = (x.val.2 ≫ q.left) ≫ p'.hom
      have hx : i.hom ≫ x.val.1 = x.val.2 ≫ p.hom := x.property
      rw [← Category.assoc, hx, Category.assoc, ← Arrow.w q, Category.assoc]⟩
  map_id p := by
    ext x <;> simp
  map_comp q q' := by
    ext x <;> simp [Category.assoc]

@[simp]
private lemma liftingTarget_obj_condition (i p : Arrow C) (x : (liftingTarget i).obj p) :
    i.hom ≫ x.val.1 = x.val.2 ≫ p.hom :=
  x.property

/-- The canonical map from `Hom(B, X)` to the compatible-pair pullback. -/
private def liftingComparison (i : Arrow C) : liftingSource i ⟶ liftingTarget i where
  app p := ↾fun g ↦
    ⟨⟨g ≫ p.hom, i.hom ≫ g⟩, (Category.assoc _ _ _).symm⟩
  naturality p p' q := by
    ext g
    change (i.right ⟶ p.left) at g
    apply Subtype.ext
    apply Prod.ext
    · change (g ≫ q.left) ≫ p'.hom = (g ≫ p.hom) ≫ q.right
      rw [Category.assoc, Category.assoc, Arrow.w q]
    · change i.hom ≫ (g ≫ q.left) = (i.hom ≫ g) ≫ q.left
      exact (Category.assoc _ _ _).symm

@[simp]
private lemma liftingComparison_app_fst (i p : Arrow C) (g : i.right ⟶ p.left) :
    (((liftingComparison i).app p) g).val.1 = g ≫ p.hom :=
  (rfl)

@[simp]
private lemma liftingComparison_app_snd (i p : Arrow C) (g : i.right ⟶ p.left) :
    (((liftingComparison i).app p) g).val.2 = i.hom ≫ g :=
  (rfl)

/-- The lifting comparison, regarded as a functor to arrows of types. -/
private def liftingComparisonFunctor (i : Arrow C) : Arrow C ⥤ Arrow (Type w) where
  obj p := Arrow.mk ((liftingComparison i).app p)
  map q := Arrow.homMk ((liftingSource i).map q) ((liftingTarget i).map q)
    ((liftingComparison i).naturality q)
  map_id p := by
    apply Arrow.hom_ext <;> simp
  map_comp q q' := by
    apply Arrow.hom_ext <;> simp

@[simp]
private lemma liftingComparisonFunctor_obj_left (i p : Arrow C) :
    ((liftingComparisonFunctor i).obj p).left = (liftingSource i).obj p :=
  (rfl)

@[simp]
private lemma liftingComparisonFunctor_obj_right (i p : Arrow C) :
    ((liftingComparisonFunctor i).obj p).right = (liftingTarget i).obj p :=
  (rfl)

@[simp]
private lemma liftingComparisonFunctor_obj_hom (i p : Arrow C) :
    ((liftingComparisonFunctor i).obj p).hom = (liftingComparison i).app p :=
  (rfl)

/-- Surjectivity of the lifting comparison is equivalent to the lifting property. -/
private lemma surjective_liftingComparison_iff (i p : Arrow C) :
    Function.Surjective ((liftingComparison i).app p) ↔
      HasLiftingProperty i.hom p.hom := by
  constructor
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := h ⟨⟨g, f⟩, sq.w.symm⟩
    change (i.right ⟶ p.left) at l
    have hl₁ := congrArg (fun x ↦ x.val.1) hl
    have hl₂ := congrArg (fun x ↦ x.val.2) hl
    exact CommSq.HasLift.mk'
      { l := l
        fac_left := by simpa only [liftingComparison_app_snd] using hl₂
        fac_right := by simpa only [liftingComparison_app_fst] using hl₁ }
  · intro h x
    let sq : CommSq x.val.2 i.hom p.hom x.val.1 := ⟨x.property.symm⟩
    obtain ⟨d⟩ := (h.sq_hasLift sq).exists_lift
    refine ⟨d.l, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact d.fac_right
    · exact d.fac_left

private def liftingTargetLeft (i : Arrow C) :
    (rightFunc ⋙ coyoneda.obj (op i.right)) ⟶
      (rightFunc ⋙ coyoneda.obj (op i.left)) :=
  CategoryTheory.Functor.whiskerLeft rightFunc (coyoneda.map i.hom.op)

private def liftingTargetRight (i : Arrow C) :
    (leftFunc ⋙ coyoneda.obj (op i.left)) ⟶
      (rightFunc ⋙ coyoneda.obj (op i.left)) :=
  CategoryTheory.Functor.whiskerRight leftToRight (coyoneda.obj (op i.left))

/-- The explicit compatible-pair pullback cone over the two maps to `Hom(A, Y)`. -/
private def liftingTargetCone (i : Arrow C) :
    PullbackCone (liftingTargetLeft i) (liftingTargetRight i) :=
  PullbackCone.mk
    { app p := ↾fun x : (liftingTarget i).obj p ↦ x.val.1 }
    { app p := ↾fun x : (liftingTarget i).obj p ↦ x.val.2 }
    (by ext p x; exact x.property)

private def isLimitLiftingTargetCone (i : Arrow C) :
    IsLimit (liftingTargetCone i) := by
  apply evaluationJointlyReflectsLimits
  intro p
  refine (IsLimit.equivOfNatIsoOfIso
    (cospanCompIso ((evaluation (Arrow C) (Type w)).obj p)
      (liftingTargetLeft i) (liftingTargetRight i))
    (((evaluation (Arrow C) (Type w)).obj p).mapCone (liftingTargetCone i))
    (Types.pullbackLimitCone _ _).cone
    (Cone.ext (Iso.refl _) ?_)).symm (Types.pullbackLimitCone _ _).isLimit
  intro j
  cases j with
  | none => rfl
  | some j => cases j <;> rfl

/-- The compatible-pair target is `κ`-accessible when both endpoints of `i` are
`κ`-presentable and `C` is a `κ`-accessible category. -/
private lemma isCardinalAccessible_liftingTarget (i : Arrow C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [IsCardinalPresentable i.left κ] [IsCardinalPresentable i.right κ] :
    (liftingTarget i).IsCardinalAccessible κ := by
  have hK : HasCardinalLT (Arrow WalkingCospan) κ :=
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  let _ (k : WalkingCospan) :
      ((cospan (liftingTargetLeft i) (liftingTargetRight i)).obj k).IsCardinalAccessible κ := by
    cases k with
    | none => dsimp [liftingTargetLeft, liftingTargetRight]; infer_instance
    | some k => cases k <;> dsimp [liftingTargetLeft, liftingTargetRight] <;> infer_instance
  exact Functor.isCardinalAccessible_of_isLimit (liftingTargetCone i)
    (isLimitLiftingTargetCone i) κ hK

/-- The lifting-comparison functor is `κ`-accessible under the same presentability hypotheses. -/
private lemma isCardinalAccessible_liftingComparisonFunctor (i : Arrow C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [IsCardinalPresentable i.left κ] [IsCardinalPresentable i.right κ] :
    (liftingComparisonFunctor i).IsCardinalAccessible κ := by
  let _ : (liftingTarget i).IsCardinalAccessible κ :=
    isCardinalAccessible_liftingTarget i κ
  let _ : (liftingSource i).IsCardinalAccessible κ := by
    dsimp [liftingSource]
    infer_instance
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ?_⟩⟩
  have := (liftingSource i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (liftingTarget i).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact { preserves {c} hc := ⟨by
    apply Comma.fstSndJointlyReflectColimit
    · exact isColimitOfPreserves (liftingSource i) hc
    · exact isColimitOfPreserves (liftingTarget i) hc⟩ }

/-- The lifting comparison of every arrow in a locally presentable category is accessible. -/
private lemma isAccessible_liftingComparisonFunctor [IsAccessibleCategory.{w} C] (i : Arrow C) :
    (liftingComparisonFunctor i).IsAccessible.{w} := by
  obtain ⟨κC, _, hC⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κA, _, hA⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op i.left))
  obtain ⟨κB, _, hB⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op i.right))
  obtain ⟨κ, _, hCκ, hAκ, hBκ⟩ := Cardinal.SharplyLT.exists_of_triple κC κA κB
  let _ : IsCardinalAccessibleCategory C κC := hC
  let _ : IsCardinalPresentable i.left κA := hA
  let _ : IsCardinalPresentable i.right κB := hB
  let _ : IsCardinalAccessibleCategory C κ := hCκ.isCardinalAccessibleCategory C
  let _ : IsCardinalPresentable i.left κ := isCardinalPresentable_of_le _ hAκ.le
  let _ : IsCardinalPresentable i.right κ := isCardinalPresentable_of_le _ hBκ.le
  exact ⟨κ, inferInstance, isCardinalAccessible_liftingComparisonFunctor i κ⟩

end CategoryTheory.Arrow

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits ObjectProperty

universe w u

variable {C : Type u} [Category.{w} C]

/-- The inverse image of surjective arrows under the lifting comparison is the right class of
the single arrow. -/
private lemma typeSurjections_inverseImage_liftingComparisonFunctor (i : Arrow C) :
    typeSurjections.inverseImage (Arrow.liftingComparisonFunctor i) =
      (single i.hom).rlp.objectPropertyArrow := by
  ext p
  rw [prop_inverseImage_iff, typeSurjections_iff,
    Arrow.liftingComparisonFunctor_obj_hom, objectPropertyArrow_iff]
  exact (Arrow.surjective_liftingComparison_iff i p).trans
    (rlp_ofHoms_iff_hasLiftingProperty Unit i.hom p.hom).symm

/-- The small intersection of the lifting-comparison preimages is the right class of `I`. -/
private lemma iInf_typeSurjections_inverseImage_liftingComparisonFunctor (I : MorphismProperty C) :
    (⨅ i : I.toSet, typeSurjections.inverseImage (Arrow.liftingComparisonFunctor i.val)) =
      I.rlp.objectPropertyArrow := by
  ext p
  simp only [iInf_apply, iInf_Prop_eq, prop_inverseImage_iff, typeSurjections_iff,
    Arrow.liftingComparisonFunctor_obj_hom, objectPropertyArrow_iff]
  constructor
  · intro h A B q hq
    exact (Arrow.surjective_liftingComparison_iff (CategoryTheory.Arrow.mk q) p).1
      (h ⟨CategoryTheory.Arrow.mk q, hq⟩)
  · intro h i
    exact (Arrow.surjective_liftingComparison_iff i.val p).2 (h i.val.hom i.property)

/-- The right class of a small morphism property in a locally presentable category is accessible
and accessibly embedded in the arrow category. -/
private theorem isAccessibleCategory_rlp_and_isClosedUnderCardinalFilteredColimits
    [IsAccessibleCategory.{w} C] (I : MorphismProperty C) [I.IsSmall.{w}] :
    IsAccessibleCategory.{w} I.rlp.objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        I.rlp.objectPropertyArrow.IsClosedUnderCardinalFilteredColimits κ := by
  let P : I.toSet → ObjectProperty (Arrow C) := fun i ↦
    typeSurjections.inverseImage (Arrow.liftingComparisonFunctor i.val)
  let _ (i : I.toSet) : (Arrow.liftingComparisonFunctor i.val).IsAccessible.{w} :=
    Arrow.isAccessible_liftingComparisonFunctor i.val
  let _ (i : I.toSet) : IsAccessibleCategory.{w} (P i).FullSubcategory :=
    isAccessibleCategory_inverseImage _ _
      exists_isClosedUnderCardinalFilteredColimits_typeSurjections
  have hP : ∀ i, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (P i).IsClosedUnderCardinalFilteredColimits κ := fun _ ↦
    exists_isClosedUnderCardinalFilteredColimits_inverseImage _ _
      exists_isClosedUnderCardinalFilteredColimits_typeSurjections
  have h := isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits P hP
  rw [iInf_typeSurjections_inverseImage_liftingComparisonFunctor] at h
  exact h

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory HomotopicalAlgebra

universe w u

variable {C : Type u} [Category.{w} C] [CategoryWithCofibrations C]
  [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  [(weakEquivalences C).HasTwoOutOfThreeProperty]

/-- A morphism is a weak equivalence exactly when the second factor of its
trivial-cofibration/fibration factorization is a trivial fibration. -/
private lemma weakEquivalence_iff_trivialFibration_rFun
    (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)) (f : Arrow C) :
    weakEquivalences C f.hom ↔ trivialFibrations C (F.rFun.obj f).hom := by
  rw [rFun_obj_hom]
  have hi : weakEquivalences C (F.i.app f) :=
    trivialCofibrations_sub_weakEquivalences C _ (F.hi f)
  constructor
  · intro hf
    refine ⟨F.hp f, (weakEquivalences C).of_precomp _ _ hi ?_⟩
    exact (F.fac_app (f := f)).symm ▸ hf
  · intro hp
    rw [← F.fac_app]
    exact (weakEquivalences C).comp_mem _ _ hi
      hp.2

/-- Weak equivalences are the inverse image of trivial fibrations under the second-factor
endofunctor of a trivial-cofibration/fibration factorization. -/
private lemma weakEquivalences_objectPropertyArrow_eq_inverseImage_rFun
    (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)) :
    (weakEquivalences C).objectPropertyArrow =
      (trivialFibrations C).objectPropertyArrow.inverseImage F.rFun := by
  ext f
  rw [objectPropertyArrow_iff, ObjectProperty.prop_inverseImage_iff,
    objectPropertyArrow_iff]
  exact F.weakEquivalence_iff_trivialFibration_rFun f

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

namespace HomotopicalAlgebra.IsCombinatorialModel

open CategoryTheory Limits MorphismProperty ObjectProperty

universe w u

variable {C : Type u} [Category.{w} C] [ModelCategory C]
variable {I J : MorphismProperty C} [I.IsSmall.{w}] [J.IsSmall.{w}]

/-- The fibrations of a combinatorial model category are the right class of `J`. -/
lemma fibrations_eq_rlp (h : IsCombinatorialModel.{w} C I J) :
    fibrations C = J.rlp := by
  rw [← trivialCofibrations_rlp C, h.isCofibrantlyGenerated.trivialCofibrations_eq, rlp_llp_rlp]

/-- The trivial fibrations of a combinatorial model category are the right class of `I`. -/
lemma trivialFibrations_eq_rlp (h : IsCombinatorialModel.{w} C I J) :
    trivialFibrations C = I.rlp := by
  rw [← cofibrations_rlp C, h.isCofibrantlyGenerated.cofibrations_eq, rlp_llp_rlp]

/-- Fibrations in a combinatorial model category form an accessible, accessibly embedded full
subcategory of the arrow category. -/
theorem isAccessibleCategory_fibrations_and_isClosedUnderCardinalFilteredColimits
    (h : IsCombinatorialModel.{w} C I J) :
    IsAccessibleCategory.{w} (fibrations C).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (fibrations C).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits κ := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  rw [h.fibrations_eq_rlp]
  exact isAccessibleCategory_rlp_and_isClosedUnderCardinalFilteredColimits J

/-- Trivial fibrations in a combinatorial model category form an accessible, accessibly embedded
full subcategory of the arrow category. -/
theorem isAccessibleCategory_trivialFibrations_and_isClosedUnderCardinalFilteredColimits
    (h : IsCombinatorialModel.{w} C I J) :
    IsAccessibleCategory.{w} (trivialFibrations C).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (trivialFibrations C).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits κ := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  rw [h.trivialFibrations_eq_rlp]
  exact isAccessibleCategory_rlp_and_isClosedUnderCardinalFilteredColimits I

/-- Weak equivalences in a combinatorial model category form an accessible, accessibly embedded
full subcategory of the arrow category. -/
theorem isAccessibleCategory_weakEquivalences_and_isClosedUnderCardinalFilteredColimits
    (h : IsCombinatorialModel.{w} C I J) :
    IsAccessibleCategory.{w} (weakEquivalences C).objectPropertyArrow.FullSubcategory ∧
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        (weakEquivalences C).objectPropertyArrow.IsClosedUnderCardinalFilteredColimits κ := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let ha := isAccessibleModel_of_isCombinatorialModel C I J h
  obtain ⟨F, hF⟩ := ha.exists_trivialCofibrations
  let _ : F.Z.IsAccessible.{w} := hF
  let _ : F.rFun.IsAccessible.{w} := F.rFun_isAccessible
  have ht := h.isAccessibleCategory_trivialFibrations_and_isClosedUnderCardinalFilteredColimits
  let _ : IsAccessibleCategory.{w} (trivialFibrations C).objectPropertyArrow.FullSubcategory :=
    ht.1
  have hp := isAccessibleCategory_inverseImage_and_isClosedUnderCardinalFilteredColimits
    (trivialFibrations C).objectPropertyArrow F.rFun ht.2
  rw [← F.weakEquivalences_objectPropertyArrow_eq_inverseImage_rFun] at hp
  exact hp

end HomotopicalAlgebra.IsCombinatorialModel
