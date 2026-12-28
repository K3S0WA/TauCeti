/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.ClovenRightComposition
public import TauCeti.CategoryTheory.MorphismProperty.LiftedFactorization
public import TauCeti.CategoryTheory.MorphismProperty.RightLifted

/-!
# Functorial factorization for right-lifted weak factorization systems

An accessible weak factorization system `(L, R)` and a right-adjoint projection from the strict
pullback of cloven right maps determine a functorial factorization for the right-lifted pair
`((R.inverseImage U).llp, R.inverseImage U)`. Strict cloven composition and the normalized unit
exhibit the first factor as a retract, proving its left lifting property. With a chosen projection
adjunction, this gives the factorization half of the lifted weak factorization system. The
middle-object functor is accessible, so the lifted system is accessible.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Proposition 2.17
  and Theorem 2.6, together with their duals.
-/

public section

open CategoryTheory
open TauCeti

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (F : FunctorialFactorizationData L R)

private def rightTransport {A : ClovR F} {B : Arrow M} (e : A.obj ≅ B) : ClovR F where
  obj := B
  str := F.rFun.map e.inv ≫ A.str ≫ e.hom
  unit := by simp [← F.point.naturality_assoc, reassoc_of% A.unit]

private def rightTransportIso {A : ClovR F} {B : Arrow M} (e : A.obj ≅ B) :
    A ≅ rightTransport F e where
  hom := ⟨e.hom, by dsimp [rightTransport]; simp⟩
  inv := ⟨e.inv, by dsimp [rightTransport]; simp⟩
  hom_inv_id := PointedEndofunctor.Algebra.Hom.ext e.hom_inv_id
  inv_hom_id := PointedEndofunctor.Algebra.Hom.ext e.inv_hom_id

@[simp] private lemma rightTransport_obj {A : ClovR F} {B : Arrow M} (e : A.obj ≅ B) :
    (rightTransport F e).obj = B := rfl

private def rightNormalize
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) : ClovR F :=
  rightTransport F (eqToIso A.eq).symm

private def rightNormalizeIso
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    A.snd ≅ rightNormalize U F A :=
  rightTransportIso F (eqToIso A.eq).symm

private theorem rightNormalizeTargetEq
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    U.mapArrow.obj A.fst = (ClovR.forget F).obj (rightNormalize U F A) :=
  ((ClovR.forget_obj F _).trans (rightTransport_obj F (eqToIso A.eq).symm)).symm

private theorem rightNormalizeSourceEq
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    A.snd.obj = (ClovR.forget F).obj (rightNormalize U F A) :=
  A.eq.symm.trans (rightNormalizeTargetEq U F A)

@[simp] private lemma rightNormalize_obj
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalize U F A).obj = U.mapArrow.obj A.fst := rfl

@[simp] private lemma rightNormalizeIso_hom_f
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalizeIso U F A).hom.f = eqToHom (rightNormalizeSourceEq U F A) := rfl

@[simp] private lemma rightNormalizeIso_inv_f
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalizeIso U F A).inv.f = eqToHom (rightNormalizeSourceEq U F A).symm := rfl

private def rightNormalized
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget F) :=
  ⟨A.fst, rightNormalize U F A, rfl⟩

@[simp] private lemma rightNormalized_fst
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalized U F A).fst = A.fst := rfl

@[simp] private lemma rightNormalized_snd
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalized U F A).snd = rightNormalize U F A := rfl

private lemma rightNormalized_eq
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (rightNormalized U F A).eq = rightNormalizeTargetEq U F A := rfl

private def rightNormalizedIso
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    A ≅ rightNormalized U F A where
  hom := ⟨𝟙 A.fst, (rightNormalizeIso U F A).hom, by
    rw [rightNormalized_eq]
    simp only [rightNormalized_fst, rightNormalized_snd]
    rw [Functor.map_id]
    simp only [Category.id_comp, ClovR.forget_map, rightNormalizeIso_hom_f,
      ]
    exact (eqToHom_trans A.eq (rightNormalizeSourceEq U F A)).symm⟩
  inv := ⟨𝟙 A.fst, (rightNormalizeIso U F A).inv, by
    rw [rightNormalized_eq]
    simp only [rightNormalized_fst, rightNormalized_snd]
    rw [Functor.map_id]
    simp only [Category.id_comp, ClovR.forget_map, rightNormalizeIso_inv_f,
      ]
    exact (eqToHom_trans (rightNormalizeTargetEq U F A)
      (rightNormalizeSourceEq U F A).symm).symm⟩
  hom_inv_id := StrictCategoricalPullback.hom_ext (by simp [rightNormalized])
    (rightNormalizeIso U F A).hom_inv_id
  inv_hom_id := StrictCategoricalPullback.hom_ext (by simp [rightNormalized])
    (rightNormalizeIso U F A).inv_hom_id

private def rightNormalizeMap
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) : U.obj Y ⟶ (rightNormalize U F A).obj.left :=
  U.map j

@[simp] private lemma rightNormalizeMap_def
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) : rightNormalizeMap U F A j = U.map j := rfl

@[simp] private lemma rightNormalizeTargetEq_left
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (eqToHom (rightNormalizeTargetEq U F A)).left = 𝟙 (U.obj A.fst.left) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightNormalizeTargetEq_right
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F)) :
    (eqToHom (rightNormalizeTargetEq U F A)).right = 𝟙 (U.obj A.fst.right) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

private noncomputable def rightCompositeClov [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) : ClovR F :=
  ClovR.comp F (rightNormalize U F A) (rightNormalizeMap U F A j) hj

private lemma rightCompositeIso_eq
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (_hj : R (U.map j)) :
    CategoryTheory.Arrow.mk (rightNormalizeMap U F A j ≫ (rightNormalize U F A).obj.hom) =
      U.mapArrow.obj (CategoryTheory.Arrow.mk (j ≫ A.fst.hom)) := by
  dsimp [rightNormalizeMap, rightNormalize, rightTransport]
  rw [U.map_comp]

@[simp] private lemma rightCompositeIso_eq_left
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeIso_eq U F A j hj)).left = 𝟙 (U.obj Y) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightCompositeIso_eq_right
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeIso_eq U F A j hj)).right = 𝟙 (U.obj A.fst.right) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightCompositeIso_eq_symm_left
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeIso_eq U F A j hj).symm).left = 𝟙 (U.obj Y) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightCompositeIso_eq_symm_right
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeIso_eq U F A j hj).symm).right = 𝟙 (U.obj A.fst.right) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

private noncomputable def rightCompositeIso [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightCompositeClov U F A j hj).obj ≅
      U.mapArrow.obj (CategoryTheory.Arrow.mk (j ≫ A.fst.hom)) :=
  eqToIso (rightCompositeIso_eq U F A j hj)

private noncomputable def rightCompositeTransport [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) : ClovR F :=
  rightTransport F (rightCompositeIso U F A j hj)

private noncomputable def rightCompositeTransportIso [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    rightCompositeClov U F A j hj ≅ rightCompositeTransport U F A j hj :=
  rightTransportIso F (rightCompositeIso U F A j hj)

private noncomputable def rightComposite [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget F) :=
  ⟨CategoryTheory.Arrow.mk (j ≫ A.fst.hom), rightCompositeTransport U F A j hj, rfl⟩

private theorem rightCompositeTargetEq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    U.mapArrow.obj (CategoryTheory.Arrow.mk (j ≫ A.fst.hom)) =
      (ClovR.forget F).obj (rightCompositeTransport U F A j hj) :=
  ((ClovR.forget_obj F _).trans (rightTransport_obj F (rightCompositeIso U F A j hj))).symm

private theorem rightCompositeSourceEq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    CategoryTheory.Arrow.mk (rightNormalizeMap U F A j ≫ (rightNormalize U F A).obj.hom) =
      (ClovR.forget F).obj (rightCompositeTransport U F A j hj) :=
  (rightCompositeIso_eq U F A j hj).trans (rightCompositeTargetEq U F A j hj)

private lemma rightCompositeTarget_source_inv [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    eqToHom (rightCompositeTargetEq U F A j hj) ≫
      eqToHom (rightCompositeSourceEq U F A j hj).symm =
        eqToHom (rightCompositeIso_eq U F A j hj).symm := by
  apply (cancel_mono (eqToHom (rightCompositeSourceEq U F A j hj))).1
  simp only [eqToHom_trans]

@[simp] private lemma rightCompositeTargetEq_left [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeTargetEq U F A j hj)).left = 𝟙 (U.obj Y) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightCompositeTargetEq_right [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (eqToHom (rightCompositeTargetEq U F A j hj)).right = 𝟙 (U.obj A.fst.right) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

@[simp] private lemma rightComposite_fst [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightComposite U F A j hj).fst = CategoryTheory.Arrow.mk (j ≫ A.fst.hom) := rfl

@[simp] private lemma rightComposite_snd [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightComposite U F A j hj).snd = rightCompositeTransport U F A j hj := rfl

private lemma rightComposite_eq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightComposite U F A j hj).eq = rightCompositeTargetEq U F A j hj := rfl

private def rightCompositeSquare
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) :
    CategoryTheory.Arrow.mk (rightNormalizeMap U F A j ≫ (rightNormalize U F A).obj.hom) ⟶
      (ClovR.forget F).obj (rightNormalize U F A) :=
  ClovR.compSquare F (rightNormalize U F A) (rightNormalizeMap U F A j)

private noncomputable def rightNormalizedCompositeSnd [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    rightCompositeTransport U F A j hj ⟶ rightNormalize U F A :=
  (rightCompositeTransportIso U F A j hj).inv ≫
    ClovR.compHom F (rightNormalize U F A) (rightNormalizeMap U F A j) hj

private lemma rightNormalizedCompositeSnd_f [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightNormalizedCompositeSnd U F A j hj).f =
      eqToHom (rightCompositeSourceEq U F A j hj).symm ≫ rightCompositeSquare U F A j := by
  rfl

private noncomputable def rightNormalizedCompositeHom [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    rightComposite U F A j hj ⟶ rightNormalized U F A where
  fst := (CategoryTheory.Arrow.homMk j (𝟙 A.fst.right) (by simp) :
    CategoryTheory.Arrow.mk (j ≫ A.fst.hom) ⟶ A.fst)
  snd := rightNormalizedCompositeSnd U F A j hj
  eq := by
    dsimp only [rightNormalized, rightComposite]
    rw [rightComposite_eq, rightNormalized_eq]
    rw! [ClovR.forget_map, rightNormalizedCompositeSnd_f]
    rw [← Category.assoc, rightCompositeTarget_source_inv]
    apply CategoryTheory.Arrow.hom_ext
    · simp only [CategoryTheory.Arrow.comp_left]
      rw [rightCompositeIso_eq_symm_left U F A j hj,
        rightNormalizeTargetEq_left U F A]
      simp_all [rightCompositeSquare, ClovR.compSquare]
    · simp only [CategoryTheory.Arrow.comp_right]
      rw [rightCompositeIso_eq_symm_right U F A j hj,
        rightNormalizeTargetEq_right U F A]
      simp_all [rightCompositeSquare, ClovR.compSquare]

private noncomputable def rightCompositeHom [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    rightComposite U F A j hj ⟶ A :=
  rightNormalizedCompositeHom U F A j hj ≫ (rightNormalizedIso U F A).inv

@[simp] private lemma rightCompositeHom_left [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightCompositeHom U F A j hj).fst.left = j := by
  change j ≫ 𝟙 A.fst.left = j
  exact Category.comp_id _

@[simp] private lemma rightCompositeHom_right [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {Y : C} (j : Y ⟶ A.fst.left) (hj : R (U.map j)) :
    (rightCompositeHom U F A j hj).fst.right = 𝟙 A.fst.right := by
  change 𝟙 A.fst.right ≫ 𝟙 A.fst.right = 𝟙 A.fst.right
  exact Category.id_comp _

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (F : FunctorialFactorizationData L R)

private def rightLiteral (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {B : Arrow C} (h : A.fst = B) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget F) :=
  ⟨B, A.snd, (congrArg U.mapArrow.obj h.symm).trans A.eq⟩

private def rightLiteralIso (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {B : Arrow C} (h : A.fst = B) : A ≅ rightLiteral U F A h :=
  eqToIso (StrictCategoricalPullback.ext h rfl)

private lemma rightLiteralIso_hom_fst
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {B : Arrow C} (h : A.fst = B) :
    (StrictCategoricalPullback.π₁ U.mapArrow (ClovR.forget F)).map
      (rightLiteralIso U F A h).hom = eqToHom h := by
  rw [StrictCategoricalPullback.π₁_map, rightLiteralIso, eqToIso.hom,
    StrictCategoricalPullback.eqToHom_fst]
  exact congrArg eqToHom (Subsingleton.elim _ _)

private lemma rightLiteralIso_inv_fst
    (A : StrictCategoricalPullback U.mapArrow (ClovR.forget F))
    {B : Arrow C} (h : A.fst = B) :
    (StrictCategoricalPullback.π₁ U.mapArrow (ClovR.forget F)).map
      (rightLiteralIso U F A h).inv = eqToHom h.symm := by
  rw [StrictCategoricalPullback.π₁_map, rightLiteralIso, eqToIso.inv,
    StrictCategoricalPullback.eqToHom_fst]
  exact congrArg eqToHom (Subsingleton.elim _ _)

variable (h : IsAccessibleWFS.{w} L R)

private lemma rightTransportFst_eq
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (clovRRightLiftedTransport U (F₀ := h.functorialFactorizationData) adj f).fst =
      CategoryTheory.Arrow.mk ((clovRRightLiftedP U
        (F₀ := h.functorialFactorizationData) adj).app f) :=
  clovRRightLiftedTransport_obj_eq U (F₀ := h.functorialFactorizationData) adj f

private noncomputable abbrev rightClovRValue
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData) :=
  rightLiteral U h.functorialFactorizationData
    (clovRRightLiftedTransport U (F₀ := h.functorialFactorizationData) adj f)
    (rightTransportFst_eq U h adj f)

private noncomputable abbrev rightClovRValueIso
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    G.obj f ≅ rightClovRValue U h adj f :=
  clovRRightLiftedTransportIso U (F₀ := h.functorialFactorizationData) adj f ≪≫
    (rightLiteralIso U h.functorialFactorizationData
      (clovRRightLiftedTransport U (F₀ := h.functorialFactorizationData) adj f)
      (rightTransportFst_eq U h adj f) :
      clovRRightLiftedTransport U (F₀ := h.functorialFactorizationData) adj f ≅
        rightClovRValue U h adj f)

private lemma rightClovRValue_unit
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom =
        (clovRRightLiftedUnitHom U (F₀ := h.functorialFactorizationData) adj f :
          f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
            (ClovR.forget h.functorialFactorizationData)).obj (rightClovRValue U h adj f)) := by
  rw [rightClovRValueIso, Iso.trans_hom, Functor.map_comp, rightLiteralIso_hom_fst]
  exact clovRRightLiftedTransport_unit U (F₀ := h.functorialFactorizationData) adj f

private noncomputable def rightClovRValueHom
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) {f : Arrow C}
    {B : StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData)}
    (q : f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).obj B) : rightClovRValue U h adj f ⟶ B :=
  (rightClovRValueIso U h adj f).inv ≫ (adj.homEquiv f B).symm q

private lemma rightClovRValue_unit_cancel
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) {f : Arrow C}
    {B : StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData)}
    (q : f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).obj B) :
    adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom ≫
      (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).inv ≫
          (StrictCategoricalPullback.π₁ U.mapArrow
            (ClovR.forget h.functorialFactorizationData)).map ((adj.homEquiv f B).symm q) =
      adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map ((adj.homEquiv f B).symm q) := by
  have hpair : (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom ≫
      (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).inv =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
  rw [← Category.assoc ((StrictCategoricalPullback.π₁ U.mapArrow
    (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom)
    ((StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).inv)
    ((StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map ((adj.homEquiv f B).symm q)),
    hpair, Category.id_comp]

private lemma rightClovRValueHom_unit
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) {f : Arrow C}
    {B : StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData)}
    (q : f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).obj B) :
    (clovRRightLiftedUnitHom U (F₀ := h.functorialFactorizationData) adj f :
      f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).obj (rightClovRValue U h adj f)) ≫
      (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueHom U h adj q) = q := by
  have hd : adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map ((adj.homEquiv f B).symm q) = q := by
    simpa only [Adjunction.homEquiv_apply] using (adj.homEquiv f B).apply_symm_apply q
  have hu := congrArg (fun k => k ≫ (StrictCategoricalPullback.π₁ U.mapArrow
    (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueHom U h adj q))
      (rightClovRValue_unit U h adj f)
  rw [rightClovRValueHom] at hu
  have hc : (adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom) ≫
      (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map
          ((rightClovRValueIso U h adj f).inv ≫ (adj.homEquiv f B).symm q) =
      adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).hom ≫
          (StrictCategoricalPullback.π₁ U.mapArrow
            (ClovR.forget h.functorialFactorizationData)).map (rightClovRValueIso U h adj f).inv ≫
            (StrictCategoricalPullback.π₁ U.mapArrow
              (ClovR.forget h.functorialFactorizationData)).map ((adj.homEquiv f B).symm q) := by
    rw [Functor.map_comp, Category.assoc]
  exact hu.symm.trans (hc.trans ((rightClovRValue_unit_cancel U h adj q).trans hd))

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)

private noncomputable abbrev rightClovRRetractionJ
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightClovRValue U h adj (CategoryTheory.Arrow.mk
      ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f))).fst.left ⟶
        (rightClovRValue U h adj f).fst.left :=
  (clovRRightLiftedP U (F₀ := h.functorialFactorizationData) adj).app
    (CategoryTheory.Arrow.mk ((clovRRightLiftedI U
      (F₀ := h.functorialFactorizationData) adj).app f))

private noncomputable abbrev rightClovRRetractionJNatural
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (G ⋙ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.leftFunc).obj
        (CategoryTheory.Arrow.mk ((clovRRightLiftedI U
          (F₀ := h.functorialFactorizationData) adj).app f)) ⟶
    (G ⋙ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.leftFunc).obj f :=
  rightClovRRetractionJ U h adj f

private lemma rightClovRRetractionJ_mem
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    R (U.map (rightClovRRetractionJ U h adj f)) :=
  clovRRightLiftedP_mem U h adj (CategoryTheory.Arrow.mk
    ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f))

private noncomputable abbrev rightClovRRetractionComposite
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData) := by
  let _ := h.isWeakFactorizationSystem
  exact rightComposite U h.functorialFactorizationData (rightClovRValue U h adj f)
    (rightClovRRetractionJ U h adj f) (rightClovRRetractionJ_mem U h adj f)

private noncomputable def rightClovRRetractionQ
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    f ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).obj
        (rightClovRRetractionComposite U h adj f) := by
  let g := CategoryTheory.Arrow.mk ((clovRRightLiftedI U
    (F₀ := h.functorialFactorizationData) adj).app f)
  exact CategoryTheory.Arrow.homMk
    ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app g) (𝟙 _) (by
      let _ := h.isWeakFactorizationSystem
      have hcomp : (rightClovRRetractionComposite U h adj f).fst.hom =
          rightClovRRetractionJNatural U h adj f ≫ (clovRRightLiftedP U
            (F₀ := h.functorialFactorizationData) adj).app f := rfl
      change (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app g ≫
        (rightClovRRetractionComposite U h adj f).fst.hom = f.hom ≫ 𝟙 f.right
      rw [Category.comp_id]
      calc
        _ = (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app g ≫
            (rightClovRRetractionJNatural U h adj f ≫ (clovRRightLiftedP U
              (F₀ := h.functorialFactorizationData) adj).app f) :=
          congrArg (fun k => (clovRRightLiftedI U
            (F₀ := h.functorialFactorizationData) adj).app g ≫ k) hcomp
        _ = ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app g ≫
            rightClovRRetractionJNatural U h adj f) ≫ (clovRRightLiftedP U
              (F₀ := h.functorialFactorizationData) adj).app f :=
          (Category.assoc _ _ _).symm
        _ = g.hom ≫ (clovRRightLiftedP U
            (F₀ := h.functorialFactorizationData) adj).app f :=
          congrArg (fun k => k ≫ (clovRRightLiftedP U
            (F₀ := h.functorialFactorizationData) adj).app f)
            (clovR_rightLifted_fac_app U (F₀ := h.functorialFactorizationData) adj g)
        _ = f.hom := clovR_rightLifted_fac_app U
          (F₀ := h.functorialFactorizationData) adj f)

private noncomputable def rightClovRRetraction
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightClovRValue U h adj f).fst.left ⟶
      (rightClovRValue U h adj (CategoryTheory.Arrow.mk
        ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f))).fst.left :=
  (rightClovRValueHom U h adj (rightClovRRetractionQ U h adj f)).fst.left

private lemma rightClovRRetractionComposite_hom
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightClovRRetractionComposite U h adj f).fst.hom =
      rightClovRRetractionJNatural U h adj f ≫ (clovRRightLiftedP U
        (F₀ := h.functorialFactorizationData) adj).app f := by
  let _ := h.isWeakFactorizationSystem
  rfl

private noncomputable abbrev rightClovRRetractionComp
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    rightClovRRetractionComposite U h adj f ⟶ rightClovRValue U h adj f := by
  let _ := h.isWeakFactorizationSystem
  exact rightCompositeHom U h.functorialFactorizationData (rightClovRValue U h adj f)
    (rightClovRRetractionJ U h adj f) (rightClovRRetractionJ_mem U h adj f)

private noncomputable abbrev rightClovRRetractionCompositeHom
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    rightClovRValue U h adj f ⟶ rightClovRValue U h adj f := by
  let _ := h.isWeakFactorizationSystem
  exact rightClovRValueHom U h adj (rightClovRRetractionQ U h adj f) ≫
    rightClovRRetractionComp U h adj f

private lemma rightClovRRetractionQ_left
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightClovRRetractionQ U h adj f).left = (clovRRightLiftedI U
      (F₀ := h.functorialFactorizationData) adj).app (CategoryTheory.Arrow.mk
        ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f)) := by
  let _ := h.isWeakFactorizationSystem
  rfl

private lemma rightClovRRetractionQ_right
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightClovRRetractionQ U h adj f).right = 𝟙 f.right := by
  let _ := h.isWeakFactorizationSystem
  rfl

private lemma rightClovRRetractionQ_unit
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    rightClovRRetractionQ U h adj f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map (rightClovRRetractionComp U h adj f) =
      clovRRightLiftedUnitHom U (F₀ := h.functorialFactorizationData) adj f := by
  let _ := h.isWeakFactorizationSystem
  apply CategoryTheory.Arrow.hom_ext
  · rw [clovRRightLiftedUnitHom_left]
    -- Strict projection and arrow composition compute on components.
    change (rightClovRRetractionQ U h adj f).left ≫
      (rightClovRRetractionComp U h adj f).fst.left =
        (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f
    rw [rightClovRRetractionQ_left, rightClovRRetractionComp, rightCompositeHom_left]
    exact clovR_rightLifted_fac_app U (F₀ := h.functorialFactorizationData) adj
      (CategoryTheory.Arrow.mk ((clovRRightLiftedI U
        (F₀ := h.functorialFactorizationData) adj).app f))
  · rw [clovRRightLiftedUnitHom_right]
    -- Strict projection and arrow composition compute on components.
    change (rightClovRRetractionQ U h adj f).right ≫
      (rightClovRRetractionComp U h adj f).fst.right = 𝟙 f.right
    rw [rightClovRRetractionQ_right, rightClovRRetractionComp, rightCompositeHom_right]
    exact Category.id_comp _

private lemma rightClovRRetractionHom_unit
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    rightClovRRetractionCompositeHom U h adj f = 𝟙 (rightClovRValue U h adj f) := by
  let _ := h.isWeakFactorizationSystem
  let q := rightClovRRetractionQ U h adj f
  let raw := (adj.homEquiv f (rightClovRRetractionComposite U h adj f)).symm q
  have hd : adj.unit.app f ≫ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).map raw = q := by
    simpa only [raw, Adjunction.homEquiv_apply] using
      (adj.homEquiv f (rightClovRRetractionComposite U h adj f)).apply_symm_apply q
  have hc : raw ≫ rightClovRRetractionComp U h adj f = (rightClovRValueIso U h adj f).hom := by
    apply (adj.homEquiv f (rightClovRValue U h adj f)).injective
    simp only [Adjunction.homEquiv_apply, Functor.map_comp]
    slice_lhs 1 2 => rw [hd]
    exact (rightClovRRetractionQ_unit U h adj f).trans (rightClovRValue_unit U h adj f).symm
  apply (cancel_epi (rightClovRValueIso U h adj f).hom).1
  change (rightClovRValueIso U h adj f).hom ≫
    ((rightClovRValueIso U h adj f).inv ≫ raw) ≫ rightClovRRetractionComp U h adj f =
      (rightClovRValueIso U h adj f).hom ≫ 𝟙 _
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, hc, Category.comp_id]

private lemma rightClovRRetraction_p
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    rightClovRRetraction U h adj f ≫ rightClovRRetractionJ U h adj f =
      𝟙 (rightClovRValue U h adj f).fst.left := by
  let _ := h.isWeakFactorizationSystem
  have hr := congrArg (fun φ => φ.fst.left) (rightClovRRetractionHom_unit U h adj f)
  change (rightClovRValueHom U h adj (rightClovRRetractionQ U h adj f)).fst.left ≫
    (rightClovRRetractionComp U h adj f).fst.left = 𝟙 _ at hr
  rw [rightClovRRetractionComp, rightCompositeHom_left] at hr
  exact hr


private lemma rightNormalizedUnit_homMk
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    clovRRightLiftedUnitHom U (F₀ := h.functorialFactorizationData) adj f =
      (CategoryTheory.Arrow.homMk
        ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f) (𝟙 _)
        ((clovR_rightLifted_fac_app U (F₀ := h.functorialFactorizationData) adj f).trans
          (Category.comp_id _).symm) : f ⟶ CategoryTheory.Arrow.mk
        ((clovRRightLiftedP U (F₀ := h.functorialFactorizationData) adj).app f)) := by
  apply CategoryTheory.Arrow.hom_ext
  · simp only [clovRRightLiftedUnitHom_left, CategoryTheory.Arrow.homMk_left]
  · simp only [clovRRightLiftedUnitHom_right, CategoryTheory.Arrow.homMk_right]

private lemma rightClovRRetractionI
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f ≫
      rightClovRRetraction U h adj f = (clovRRightLiftedI U
        (F₀ := h.functorialFactorizationData) adj).app (CategoryTheory.Arrow.mk
          ((clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f)) := by
  have hi := congrArg CategoryTheory.Arrow.Hom.left
    (rightClovRValueHom_unit U h adj (rightClovRRetractionQ U h adj f))
  rw [rightNormalizedUnit_homMk, rightClovRRetractionQ_left] at hi
  -- Strict projection and arrow composition compute on components.
  change (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f ≫
    (rightClovRValueHom U h adj (rightClovRRetractionQ U h adj f)).fst.left =
      (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app
        (CategoryTheory.Arrow.mk ((clovRRightLiftedI U
          (F₀ := h.functorialFactorizationData) adj).app f)) at hi
  exact hi

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)

private noncomputable abbrev rightLiftedClovR
    {A B : C} (r : A ⟶ B) (hr : (R.inverseImage U) r) :
    StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData) := by
  let _ := h.isWeakFactorizationSystem
  exact ⟨CategoryTheory.Arrow.mk r,
    ClovR.ofRightClass h.functorialFactorizationData (U.map r) hr, rfl⟩

/-- For an accessible weak factorization system and the given projection adjunction, the
first factor of the lifted cloven factorization has the left lifting property against every
morphism in `R.inverseImage U`. -/
lemma clovRRightLiftedI_llp
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (R.inverseImage U).llp ((clovRRightLiftedI U
      (F₀ := h.functorialFactorizationData) adj).app f) := by
  let _ := h.isWeakFactorizationSystem
  intro A B r hr
  refine ⟨fun {a b} sq => ?_⟩
  let g := CategoryTheory.Arrow.mk ((clovRRightLiftedI U
    (F₀ := h.functorialFactorizationData) adj).app f)
  let q : g ⟶ (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).obj (rightLiftedClovR U h r hr) :=
    CategoryTheory.Arrow.homMk a b sq.w
  let d := rightClovRValueHom U h adj q
  have hd := rightClovRValueHom_unit U h adj q
  have hdl := congrArg CategoryTheory.Arrow.Hom.left hd
  have hdr := congrArg CategoryTheory.Arrow.Hom.right hd
  rw [rightNormalizedUnit_homMk] at hdl
  rw [rightNormalizedUnit_homMk] at hdr
  -- Strict projection and arrow composition compute on components.
  change (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app g ≫
    d.fst.left = a at hdl
  change 𝟙 _ ≫ d.fst.right = b at hdr
  rw [Category.id_comp] at hdr
  have hbottom : d.fst.left ≫ r = rightClovRRetractionJ U h adj f ≫ b := by
    have hw := d.fst.w
    change d.fst.left ≫ r = rightClovRRetractionJ U h adj f ≫ d.fst.right at hw
    rw [hdr] at hw
    exact hw
  refine CommSq.HasLift.mk' ⟨rightClovRRetraction U h adj f ≫ d.fst.left, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ d.fst.left)
      (rightClovRRetractionI U h adj f)).trans hdl)
  · exact (Category.assoc _ _ _).trans ((congrArg (fun k =>
      rightClovRRetraction U h adj f ≫ k) hbottom).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ b)
        (rightClovRRetraction_p U h adj f)).trans (Category.id_comp _))))

/-- For an accessible weak factorization system `(L, R)` and the given projection
adjunction, the functorial factorization of `((R.inverseImage U).llp, R.inverseImage U)` whose
first and second factors are the lifted cloven factorization maps. -/
-- Exposed for the map-statement exception: these computation types use the middle functor.
@[expose]
noncomputable def rightLiftedFactorization
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) :
    FunctorialFactorizationData (R.inverseImage U).llp (R.inverseImage U) where
  Z := G ⋙ StrictCategoricalPullback.π₁ U.mapArrow
    (ClovR.forget h.functorialFactorizationData) ⋙ Arrow.leftFunc
  i := clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj
  p := clovRRightLiftedP U (F₀ := h.functorialFactorizationData) adj
  fac := by ext f; exact clovR_rightLifted_fac_app U (F₀ := h.functorialFactorizationData) adj f
  hi := clovRRightLiftedI_llp U h adj
  hp := clovRRightLiftedP_mem U h adj

/-- The middle object of `rightLiftedFactorization` at `f` is the left endpoint of the
first projection of `G.obj f`. -/
@[simp] lemma rightLiftedFactorization_Z_obj
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightLiftedFactorization U h adj).Z.obj f =
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).obj (G.obj f)).left := by
  simp only [rightLiftedFactorization, Functor.comp_obj, Arrow.leftFunc_obj]

/-- On a square `φ`, the middle-object map of `rightLiftedFactorization` is the left
component of the first projection of `G.map φ`. -/
@[simp] lemma rightLiftedFactorization_Z_map
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) {f g : Arrow C} (φ : f ⟶ g) :
    (rightLiftedFactorization U h adj).Z.map φ =
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (ClovR.forget h.functorialFactorizationData)).map (G.map φ)).left := by
  simp only [rightLiftedFactorization, Functor.comp_map, Arrow.leftFunc_map]

/-- The first factor of `rightLiftedFactorization` is the first factor of the underlying
lifted cloven factorization. -/
@[simp] lemma rightLiftedFactorization_i_app
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightLiftedFactorization U h adj).i.app f =
      (clovRRightLiftedI U (F₀ := h.functorialFactorizationData) adj).app f := by
  simp only [rightLiftedFactorization]

/-- The second factor of `rightLiftedFactorization` is the second factor of the underlying
lifted cloven factorization. -/
@[simp] lemma rightLiftedFactorization_p_app
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) (f : Arrow C) :
    (rightLiftedFactorization U h adj).p.app f =
      (clovRRightLiftedP U (F₀ := h.functorialFactorizationData) adj).app f := by
  simp only [rightLiftedFactorization]

/-- For an accessible weak factorization system and the given projection adjunction, the
right-lifted pair `((R.inverseImage U).llp, R.inverseImage U)` has factorizations. -/
theorem rightLiftedHasFactorization
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) :
    HasFactorization (R.inverseImage U).llp (R.inverseImage U) :=
  ⟨fun f => ⟨(rightLiftedFactorization U h adj).factorizationData f⟩⟩

include h

/-- For an accessible weak factorization system `(L, R)`, a right adjoint `U`, and the given
projection adjunction, the pair `((R.inverseImage U).llp, R.inverseImage U)` is a weak
factorization system. -/
theorem isWeakFactorizationSystem_rightLifted_of_adjunction [U.IsRightAdjoint]
    {G : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)}
    (adj : G ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) :
    IsWeakFactorizationSystem (R.inverseImage U).llp (R.inverseImage U) := by
  let _ := h.isWeakFactorizationSystem
  exact
    { rlp := rightLifted_llp_rlp L R U
      llp := rfl
      hasFactorization := rightLiftedHasFactorization U h adj }

/-- For an accessible weak factorization system on a locally presentable category and a right
adjoint `U`, the functorial factorization of the right-lifted pair obtained from the chosen
projection adjunction. -/
noncomputable def rightLiftedFactorizationChosen [IsLocallyPresentable.{w} C]
    [U.IsRightAdjoint] : FunctorialFactorizationData (R.inverseImage U).llp (R.inverseImage U) := by
  letI := isRightAdjoint_clovR_rightLifted_π₁ U h
  exact rightLiftedFactorization U h (Adjunction.ofIsRightAdjoint
    (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)))

include h

/-- For an accessible weak factorization system, a locally presentable category `C`, and a
right adjoint `U`, the right-lifted pair has factorizations. -/
theorem rightLiftedHasFactorizationChosen [IsLocallyPresentable.{w} C]
    [U.IsRightAdjoint] : HasFactorization (R.inverseImage U).llp (R.inverseImage U) :=
  ⟨fun f => ⟨(rightLiftedFactorizationChosen U h).factorizationData f⟩⟩

/-- For an accessible weak factorization system `(L, R)`, a locally presentable category `C`,
and a right adjoint `U`, the right-lifted pair is a weak factorization system. -/
theorem isWeakFactorizationSystem_rightLifted_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    [U.IsRightAdjoint] : IsWeakFactorizationSystem (R.inverseImage U).llp (R.inverseImage U) := by
  let _ := h.isWeakFactorizationSystem
  exact
    { rlp := rightLifted_llp_rlp L R U
      llp := rfl
      hasFactorization := rightLiftedHasFactorizationChosen U h }

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open CategoryTheory.Limits FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {C : Type u₂} [Category.{v₁} K] [Category.{v₂} C]
  {L R : MorphismProperty C} (h : IsAccessibleWFS.{w} L R)

include h

/-- For an accessible weak factorization system on `C`, a locally presentable category `K`, and
a right adjoint `U : K ⥤ C`, the right-lifted pair is an accessible weak factorization system. -/
theorem isAccessibleWFS_rightLifted [IsLocallyPresentable.{w} K]
    (U : K ⥤ C) [U.IsRightAdjoint] :
    IsAccessibleWFS.{w} (R.inverseImage U).llp (R.inverseImage U) := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let _ : IsLocallyPresentable.{w} (StrictCategoricalPullback U.mapArrow
      (ClovR.forget h.functorialFactorizationData)) :=
    isLocallyPresentable_clovR_rightLifted U h
  let _ : (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).IsRightAdjoint :=
    isRightAdjoint_clovR_rightLifted_π₁ U h
  let _ : (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).IsAccessible.{w} :=
    Functor.isAccessible_of_isRightAdjoint _
  let _ : PreservesColimitsOfSize.{w, w} (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).leftAdjoint :=
    (Adjunction.ofIsLeftAdjoint _).leftAdjoint_preservesColimits
  let _ : (StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).leftAdjoint.IsAccessible.{w} :=
    Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0
  refine IsAccessibleWFS.of inferInstance
    (isWeakFactorizationSystem_rightLifted_of_isLocallyPresentable U h)
    (rightLiftedFactorizationChosen U h) ?_
  -- The chosen factorization's middle functor is this exact composite.
  change ((StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData)).leftAdjoint ⋙
    StrictCategoricalPullback.π₁ U.mapArrow
      (ClovR.forget h.functorialFactorizationData) ⋙ Arrow.leftFunc).IsAccessible.{w}
  infer_instance

end CategoryTheory.MorphismProperty
