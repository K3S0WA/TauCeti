/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.ClovenComposition
public import TauCeti.CategoryTheory.MorphismProperty.Lifted
public import TauCeti.CategoryTheory.MorphismProperty.LiftedFactorization

/-!
# Functorial factorization for left-lifted weak factorization systems

An accessible weak factorization system `(L, R)` and a left-adjoint projection from the strict
pullback of cloven left maps determine a functorial factorization for the left-lifted pair
`(L.inverseImage V, (L.inverseImage V).rlp)`. Strict cloven composition and the normalized
counit exhibit the second factor as a retract, proving its right lifting property. With a chosen
projection adjunction, this gives the factorization half of the lifted weak factorization system.
The middle-object functor is accessible, so the lifted system is accessible.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Proposition 2.17
  and Theorem 2.6.
-/

public section

open CategoryTheory
open TauCeti

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (F : FunctorialFactorizationData L R)

private def leftTransport {A : ClovL F} {B : Arrow M} (e : A.obj ≅ B) : ClovL F where
  obj := B
  str := e.inv ≫ A.str ≫ F.lFun.map e.hom
  counit := by simp [reassoc_of% A.counit]

private def leftTransportIso {A : ClovL F} {B : Arrow M} (e : A.obj ≅ B) :
    A ≅ leftTransport F e where
  hom := ⟨e.hom, by dsimp [leftTransport]; simp⟩
  inv := ⟨e.inv, by dsimp [leftTransport]; simp⟩
  hom_inv_id := CopointedEndofunctor.Coalgebra.Hom.ext e.hom_inv_id
  inv_hom_id := CopointedEndofunctor.Coalgebra.Hom.ext e.inv_hom_id

@[simp] private lemma leftTransport_obj {A : ClovL F} {B : Arrow M} (e : A.obj ≅ B) :
    (leftTransport F e).obj = B := rfl

@[simp] private lemma leftTransportIso_hom_f {A : ClovL F} {B : Arrow M}
    (e : A.obj ≅ B) : (leftTransportIso F e).hom.f = e.hom := rfl

@[simp] private lemma leftTransportIso_inv_f {A : ClovL F} {B : Arrow M}
    (e : A.obj ≅ B) : (leftTransportIso F e).inv.f = e.inv := rfl

private def leftNormalize
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) : ClovL F :=
  leftTransport F (eqToIso A.eq).symm

private def leftNormalizeIso
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    A.snd ≅ leftNormalize V F A :=
  leftTransportIso F (eqToIso A.eq).symm

private theorem leftNormalizeTargetEq
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    V.mapArrow.obj A.fst = (ClovL.forget F).obj (leftNormalize V F A) :=
  ((ClovL.forget_obj F _).trans (leftTransport_obj F (eqToIso A.eq).symm)).symm

private lemma leftNormalizeTargetEq_hom
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    eqToHom (leftNormalizeTargetEq V F A) =
      𝟙 ((ClovL.forget F).obj (leftNormalize V F A)) := by
  exact eqToHom_refl _ _

@[simp] private lemma leftNormalizeTargetEq_left
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (eqToHom (leftNormalizeTargetEq V F A)).left = 𝟙 (V.obj A.fst.left) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma leftNormalizeTargetEq_right
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (eqToHom (leftNormalizeTargetEq V F A)).right = 𝟙 (V.obj A.fst.right) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

private lemma leftNormalizeTargetEq_rfl
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    leftNormalizeTargetEq V F A = rfl := Subsingleton.elim _ _

private theorem leftNormalizeSourceEq
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    A.snd.obj = (ClovL.forget F).obj (leftNormalize V F A) :=
  A.eq.symm.trans (leftNormalizeTargetEq V F A)

@[simp] private lemma leftNormalize_obj
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalize V F A).obj = V.mapArrow.obj A.fst := rfl

private def leftNormalizeMap
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) :
    (leftNormalize V F A).obj.right ⟶ V.obj Y :=
  V.map j

@[simp] private lemma leftNormalizeMap_def
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) :
    leftNormalizeMap V F A j = V.map j := rfl

@[simp] private lemma leftNormalizeIso_hom_f
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalizeIso V F A).hom.f = eqToHom (leftNormalizeSourceEq V F A) := rfl

@[simp] private lemma leftNormalizeIso_inv_f
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalizeIso V F A).inv.f = eqToHom (leftNormalizeSourceEq V F A).symm := rfl

private def leftNormalized
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget F) :=
  ⟨A.fst, leftNormalize V F A, rfl⟩

@[simp] private lemma leftNormalized_fst
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalized V F A).fst = A.fst := rfl

@[simp] private lemma leftNormalized_snd
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalized V F A).snd = leftNormalize V F A := rfl

private lemma leftNormalized_eq
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    (leftNormalized V F A).eq =
      leftNormalizeTargetEq V F A := rfl

private def leftNormalizedIso
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F)) :
    A ≅ leftNormalized V F A where
  hom := ⟨𝟙 A.fst, (leftNormalizeIso V F A).hom, by
    rw [leftNormalized_eq]
    simp only [leftNormalized_fst, leftNormalized_snd]
    rw [Functor.map_id]
    simp only [Category.id_comp, ClovL.forget_map, leftNormalizeIso_hom_f,
      ]
    exact (eqToHom_trans A.eq (leftNormalizeSourceEq V F A)).symm⟩
  inv := ⟨𝟙 A.fst, (leftNormalizeIso V F A).inv, by
    rw [leftNormalized_eq]
    simp only [leftNormalized_fst, leftNormalized_snd]
    rw [Functor.map_id]
    simp only [Category.id_comp, ClovL.forget_map, leftNormalizeIso_inv_f,
      ]
    exact (eqToHom_trans (leftNormalizeTargetEq V F A)
      (leftNormalizeSourceEq V F A).symm).symm⟩
  hom_inv_id := StrictCategoricalPullback.hom_ext (by simp [leftNormalized])
    (leftNormalizeIso V F A).hom_inv_id
  inv_hom_id := StrictCategoricalPullback.hom_ext (by simp [leftNormalized])
    (leftNormalizeIso V F A).inv_hom_id

private noncomputable def leftCompositeClovL [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) : ClovL F :=
  ClovL.compClovL F (leftNormalize V F A) (leftNormalizeMap V F A j) hj

private lemma leftCompositeIso_eq
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (_hj : L (V.map j)) :
    CategoryTheory.Arrow.mk
        ((leftNormalize V F A).obj.hom ≫ leftNormalizeMap V F A j) =
      V.mapArrow.obj (CategoryTheory.Arrow.mk (A.fst.hom ≫ j)) := by
  dsimp [leftNormalizeMap, leftNormalize, leftTransport]
  rw [V.map_comp]

@[simp] private lemma leftCompositeIso_eq_left
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (eqToHom (leftCompositeIso_eq V F A j hj)).left = 𝟙 (V.obj A.fst.left) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma leftCompositeIso_eq_right
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (eqToHom (leftCompositeIso_eq V F A j hj)).right = 𝟙 (V.obj Y) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

private noncomputable def leftCompositeIso [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftCompositeClovL V F A j hj).obj ≅
      V.mapArrow.obj (CategoryTheory.Arrow.mk (A.fst.hom ≫ j)) :=
  eqToIso (leftCompositeIso_eq V F A j hj)

private noncomputable def leftCompositeTransport [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) : ClovL F :=
  leftTransport F (leftCompositeIso V F A j hj)

private noncomputable def leftCompositeTransportIso [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    leftCompositeClovL V F A j hj ≅ leftCompositeTransport V F A j hj :=
  leftTransportIso F (leftCompositeIso V F A j hj)

private noncomputable def leftComposite [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget F) :=
  ⟨CategoryTheory.Arrow.mk (A.fst.hom ≫ j), leftCompositeTransport V F A j hj, rfl⟩

private theorem leftCompositeTransportTargetEq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    V.mapArrow.obj (CategoryTheory.Arrow.mk (A.fst.hom ≫ j)) =
      (ClovL.forget F).obj (leftCompositeTransport V F A j hj) :=
  ((ClovL.forget_obj F _).trans
    (leftTransport_obj F (leftCompositeIso V F A j hj))).symm

private lemma leftCompositeTransportTargetEq_hom [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    eqToHom (leftCompositeTransportTargetEq V F A j hj) =
      𝟙 ((ClovL.forget F).obj (leftCompositeTransport V F A j hj)) := by
  exact eqToHom_refl _ _

private lemma leftCompositeTransportTargetEq_rfl [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    leftCompositeTransportTargetEq V F A j hj = rfl := Subsingleton.elim _ _

private theorem leftCompositeTransportSourceEq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    CategoryTheory.Arrow.mk
        ((leftNormalize V F A).obj.hom ≫ leftNormalizeMap V F A j) =
      (ClovL.forget F).obj (leftCompositeTransport V F A j hj) :=
  (leftCompositeIso_eq V F A j hj).trans
    (leftCompositeTransportTargetEq V F A j hj)

@[simp] private lemma leftCompositeTransportTargetEq_left [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (eqToHom (leftCompositeTransportTargetEq V F A j hj)).left =
      𝟙 (V.obj A.fst.left) := by
  apply (CategoryTheory.Arrow.eqToHom_left _).trans
  exact eqToHom_refl _ _

@[simp] private lemma leftCompositeTransportTargetEq_right [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (eqToHom (leftCompositeTransportTargetEq V F A j hj)).right = 𝟙 (V.obj Y) := by
  apply (CategoryTheory.Arrow.eqToHom_right _).trans
  exact eqToHom_refl _ _

private lemma leftCompositeTransportSourceEq_eq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    leftCompositeTransportSourceEq V F A j hj = leftCompositeIso_eq V F A j hj :=
  Subsingleton.elim _ _


@[simp] private lemma leftCompositeTransport_obj [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftCompositeTransport V F A j hj).obj =
      V.mapArrow.obj (CategoryTheory.Arrow.mk (A.fst.hom ≫ j)) := rfl

@[simp] private lemma leftComposite_fst [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftComposite V F A j hj).fst = CategoryTheory.Arrow.mk (A.fst.hom ≫ j) := rfl

@[simp] private lemma leftComposite_snd [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftComposite V F A j hj).snd = leftCompositeTransport V F A j hj := rfl

private lemma leftComposite_eq [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftComposite V F A j hj).eq =
      leftCompositeTransportTargetEq V F A j hj := rfl

private def leftNormalizedCompSquare
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) :
    (ClovL.forget F).obj (leftNormalize V F A) ⟶
      CategoryTheory.Arrow.mk
        ((leftNormalize V F A).obj.hom ≫ leftNormalizeMap V F A j) :=
  ClovL.compSquare (leftNormalize V F A) (leftNormalizeMap V F A j)

@[simp] private lemma leftNormalizedCompSquare_left
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) :
    (leftNormalizedCompSquare V F A j).left = 𝟙 _ := rfl

@[simp] private lemma leftNormalizedCompSquare_right
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) :
    (leftNormalizedCompSquare V F A j).right = leftNormalizeMap V F A j := rfl

private noncomputable def leftNormalizedCompositeSnd [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    leftNormalize V F A ⟶ leftCompositeTransport V F A j hj :=
  ClovL.compClovLMor F (leftNormalize V F A) (leftNormalizeMap V F A j) hj ≫
    (leftCompositeTransportIso V F A j hj).hom

private lemma leftNormalizedCompositeSnd_f [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftNormalizedCompositeSnd V F A j hj).f =
      leftNormalizedCompSquare V F A j ≫
        eqToHom (leftCompositeTransportSourceEq V F A j hj) := by
  rfl

private noncomputable def leftNormalizedCompositeHom [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    leftNormalized V F A ⟶ leftComposite V F A j hj where
  fst := (CategoryTheory.Arrow.homMk (𝟙 A.fst.left) j (by simp) :
    A.fst ⟶ CategoryTheory.Arrow.mk (A.fst.hom ≫ j))
  snd := leftNormalizedCompositeSnd V F A j hj
  eq := by
    dsimp only [leftNormalized, leftComposite]
    rw! [ClovL.forget_map, leftNormalizedCompositeSnd_f]
    rw [leftComposite_eq, leftNormalized_eq]
    rw [show leftCompositeTransportSourceEq V F A j hj =
      (leftCompositeIso_eq V F A j hj).trans
        (leftCompositeTransportTargetEq V F A j hj) from Subsingleton.elim _ _]
    rw [(eqToHom_trans (leftCompositeIso_eq V F A j hj)
      (leftCompositeTransportTargetEq V F A j hj)).symm, ← Category.assoc]
    apply CategoryTheory.Arrow.hom_ext
    · simp only [CategoryTheory.Arrow.comp_left]
      rw [leftCompositeIso_eq_left V F A j hj,
        leftCompositeTransportTargetEq_left V F A j hj,
        leftNormalizeTargetEq_left V F A]
      simp_all
    · simp only [CategoryTheory.Arrow.comp_right]
      rw [leftCompositeIso_eq_right V F A j hj,
        leftCompositeTransportTargetEq_right V F A j hj,
        leftNormalizeTargetEq_right V F A]
      simp_all

private noncomputable def leftCompositeHom [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    A ⟶ leftComposite V F A j hj :=
  (leftNormalizedIso V F A).hom ≫ leftNormalizedCompositeHom V F A j hj

@[simp] private lemma leftCompositeHom_left [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftCompositeHom V F A j hj).fst.left = 𝟙 A.fst.left := by
  change 𝟙 A.fst.left ≫ 𝟙 A.fst.left = 𝟙 A.fst.left
  exact Category.id_comp _

@[simp] private lemma leftCompositeHom_right [IsWeakFactorizationSystem L R]
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {Y : K} (j : A.fst.right ⟶ Y) (hj : L (V.map j)) :
    (leftCompositeHom V F A j hj).fst.right = j := by
  change 𝟙 A.fst.right ≫ j = j
  exact Category.id_comp _

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (F : FunctorialFactorizationData L R)

private def leftLiteral (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {B : Arrow K} (h : A.fst = B) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget F) :=
  ⟨B, A.snd, (congrArg V.mapArrow.obj h.symm).trans A.eq⟩

private def leftLiteralIso (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {B : Arrow K} (h : A.fst = B) : A ≅ leftLiteral V F A h :=
  eqToIso (StrictCategoricalPullback.ext h rfl)

private lemma leftLiteralIso_hom_fst
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {B : Arrow K} (h : A.fst = B) :
    (StrictCategoricalPullback.π₁ V.mapArrow (ClovL.forget F)).map
      (leftLiteralIso V F A h).hom = eqToHom h := by
  rw [StrictCategoricalPullback.π₁_map, leftLiteralIso, eqToIso.hom,
    StrictCategoricalPullback.eqToHom_fst]
  change eqToHom (congrArg StrictCategoricalPullback.fst
    (StrictCategoricalPullback.ext (x := A) (y := leftLiteral V F A h) h rfl)) = eqToHom h
  exact congrArg eqToHom (Subsingleton.elim _ _)

private lemma leftLiteralIso_inv_fst
    (A : StrictCategoricalPullback V.mapArrow (ClovL.forget F))
    {B : Arrow K} (h : A.fst = B) :
    (StrictCategoricalPullback.π₁ V.mapArrow (ClovL.forget F)).map
      (leftLiteralIso V F A h).inv = eqToHom h.symm := by
  rw [StrictCategoricalPullback.π₁_map, leftLiteralIso, eqToIso.inv,
    StrictCategoricalPullback.eqToHom_fst]
  change eqToHom (congrArg StrictCategoricalPullback.fst
    (StrictCategoricalPullback.ext (x := A) (y := leftLiteral V F A h) h rfl).symm) = eqToHom h.symm
  exact congrArg eqToHom (Subsingleton.elim _ _)

variable (h : IsAccessibleWFS.{w} L R)

private lemma leftTransport_fst_eq
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (clovLLeftLiftedTransport V (F := h.functorialFactorizationData) adj f).fst =
      CategoryTheory.Arrow.mk ((clovLLeftLiftedI V
        (F := h.functorialFactorizationData) adj).app f) :=
  clovLLeftLiftedTransport_obj_eq V (F := h.functorialFactorizationData) adj f

private noncomputable abbrev leftClovLValue
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData) :=
  leftLiteral V h.functorialFactorizationData
    (clovLLeftLiftedTransport V (F := h.functorialFactorizationData) adj f)
    (leftTransport_fst_eq V h adj f)

private noncomputable abbrev leftClovLValueIso
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    G.obj f ≅ leftClovLValue V h adj f :=
  clovLLeftLiftedTransportIso V (F := h.functorialFactorizationData) adj f ≪≫
    (leftLiteralIso V h.functorialFactorizationData
      (clovLLeftLiftedTransport V (F := h.functorialFactorizationData) adj f)
      (leftTransport_fst_eq V h adj f) :
      clovLLeftLiftedTransport V (F := h.functorialFactorizationData) adj f ≅
        leftClovLValue V h adj f)

private lemma leftClovLValue_counit
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).map (leftClovLValueIso V h adj f).inv ≫
        adj.counit.app f = (clovLLeftLiftedCounitHom V
          (F := h.functorialFactorizationData) adj f :
          (StrictCategoricalPullback.π₁ V.mapArrow
            (ClovL.forget h.functorialFactorizationData)).obj (leftClovLValue V h adj f) ⟶ f) := by
  rw [leftClovLValueIso, Iso.trans_inv, Functor.map_comp, Category.assoc,
    leftLiteralIso_inv_fst]
  exact clovLLeftLiftedTransport_counit V (F := h.functorialFactorizationData) adj f

private noncomputable def leftClovLValueHom
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) {f : Arrow K}
    {B : StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData)}
    (q : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).obj B ⟶ f) : B ⟶ leftClovLValue V h adj f :=
  adj.homEquiv B f q ≫ (leftClovLValueIso V h adj f).hom

private lemma leftClovLValueHom_counit
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) {f : Arrow K}
    {B : StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData)}
    (q : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).obj B ⟶ f) :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).map (leftClovLValueHom V h adj q) ≫
        (clovLLeftLiftedCounitHom V (F := h.functorialFactorizationData) adj f :
          (StrictCategoricalPullback.π₁ V.mapArrow
            (ClovL.forget h.functorialFactorizationData)).obj
              (leftClovLValue V h adj f) ⟶ f) = q := by
  have hd : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).map (adj.homEquiv B f q) ≫
        adj.counit.app f = q := by
    simpa only [Adjunction.homEquiv_counit] using (adj.homEquiv B f).symm_apply_apply q
  rw [leftClovLValueHom, Functor.map_comp, ← leftClovLValue_counit]
  slice_lhs 2 3 => rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
  simpa only [Category.id_comp] using hd

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

private noncomputable abbrev leftClovLRetractionJ
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLValue V h adj f).fst.right ⟶
      (leftClovLValue V h adj (CategoryTheory.Arrow.mk
        ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f))).fst.right :=
  (clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app
    (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
      (F := h.functorialFactorizationData) adj).app f))

private noncomputable abbrev leftClovLRetractionJNatural
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj f ⟶
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj
        (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
          (F := h.functorialFactorizationData) adj).app f)) :=
  leftClovLRetractionJ V h adj f

private lemma leftClovLRetractionJ_mem
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    L (V.map (leftClovLRetractionJ V h adj f)) :=
  clovLLeftLiftedI_mem V h adj (CategoryTheory.Arrow.mk
    ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f))

private noncomputable abbrev leftClovLRetractionComposite
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData) := by
  let _ := h.isWeakFactorizationSystem
  exact leftComposite V h.functorialFactorizationData (leftClovLValue V h adj f)
    (leftClovLRetractionJ V h adj f) (leftClovLRetractionJ_mem V h adj f)

private noncomputable abbrev leftClovLRetractionC
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLValue V h adj f ⟶ leftClovLRetractionComposite V h adj f := by
  let _ := h.isWeakFactorizationSystem
  exact leftCompositeHom V h.functorialFactorizationData (leftClovLValue V h adj f)
    (leftClovLRetractionJ V h adj f) (leftClovLRetractionJ_mem V h adj f)

private lemma leftClovLRetractionComposite_fst
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLRetractionComposite V h adj f).fst = CategoryTheory.Arrow.mk
      ((clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f ≫
        leftClovLRetractionJ V h adj f) := by
  let _ := h.isWeakFactorizationSystem
  rfl

private lemma leftClovLRetractionComposite_hom
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLRetractionComposite V h adj f).fst.hom =
      (clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f ≫
        leftClovLRetractionJNatural V h adj f := by
  let _ := h.isWeakFactorizationSystem
  rfl

private noncomputable def leftClovLRetractionQ
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).obj
        (leftClovLRetractionComposite V h adj f) ⟶ f := by
  let g := CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
    (F := h.functorialFactorizationData) adj).app f)
  exact (CategoryTheory.Arrow.homMk (𝟙 _)
    ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app g) (by
      let _ := h.isWeakFactorizationSystem
      change 𝟙 f.left ≫ f.hom = (leftClovLRetractionComposite V h adj f).fst.hom ≫
        (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app g
      rw [leftClovLRetractionComposite_hom]
      exact (by
        calc
          𝟙 f.left ≫ f.hom = f.hom := Category.id_comp _
          _ = (clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f ≫
              (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f :=
            (clovL_leftLifted_fac_app V (F := h.functorialFactorizationData) adj f).symm
          _ = (clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f ≫
              (leftClovLRetractionJNatural V h adj f ≫
                (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app g) := by
            rw [leftClovLRetractionJNatural, clovL_leftLifted_fac_app,
              clovL_leftLifted_fac_app]
            exact (clovL_leftLifted_fac_app V (F := h.functorialFactorizationData) adj f).symm
          _ = ((clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f ≫
              leftClovLRetractionJNatural V h adj f) ≫
                (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app g :=
            (Category.assoc _ _ _).symm)) :
      (leftClovLRetractionComposite V h adj f).fst ⟶ f)

private lemma leftClovLRetractionQ_left
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLRetractionQ V h adj f).left = 𝟙 f.left := by
  let _ := h.isWeakFactorizationSystem
  rfl

private lemma leftClovLRetractionQ_right
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLRetractionQ V h adj f).right = (clovLLeftLiftedP V
      (F := h.functorialFactorizationData) adj).app (CategoryTheory.Arrow.mk
        ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f)) := by
  let _ := h.isWeakFactorizationSystem
  rfl

private noncomputable def leftClovLRetraction
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftClovLValue V h adj (CategoryTheory.Arrow.mk
      ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f))).fst.right ⟶
        (leftClovLValue V h adj f).fst.right :=
  (leftClovLValueHom V h adj (leftClovLRetractionQ V h adj f)).fst.right

private lemma leftClovLRetractionC_Q
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).map (leftClovLRetractionC V h adj f) ≫
        leftClovLRetractionQ V h adj f =
      (clovLLeftLiftedCounitHom V (F := h.functorialFactorizationData) adj f :
        (StrictCategoricalPullback.π₁ V.mapArrow
          (ClovL.forget h.functorialFactorizationData)).obj (leftClovLValue V h adj f) ⟶ f) := by
  let _ := h.isWeakFactorizationSystem
  apply CategoryTheory.Arrow.hom_ext
  · rw [clovLLeftLiftedCounitHom_left]
    -- Strict projection and arrow composition compute on components.
    change (leftClovLRetractionC V h adj f).fst.left ≫
      (leftClovLRetractionQ V h adj f).left = 𝟙 f.left
    rw [leftClovLRetractionC, leftCompositeHom_left]
    rw [leftClovLRetractionQ_left]
    change 𝟙 f.left ≫ 𝟙 f.left = 𝟙 f.left
    exact Category.id_comp _
  · rw [clovLLeftLiftedCounitHom_right]
    -- Strict projection and arrow composition compute on components.
    change (leftClovLRetractionC V h adj f).fst.right ≫ (leftClovLRetractionQ V h adj f).right =
      (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f
    rw [leftClovLRetractionC, leftCompositeHom_right]
    rw [leftClovLRetractionQ_right]
    exact clovL_leftLifted_fac_app V (F := h.functorialFactorizationData) adj
      (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
        (F := h.functorialFactorizationData) adj).app f))

private lemma leftClovLRetractionC_retraction
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetractionC V h adj f ≫ leftClovLValueHom V h adj (leftClovLRetractionQ V h adj f) =
      𝟙 (leftClovLValue V h adj f) := by
  let _ := h.isWeakFactorizationSystem
  let B := leftClovLRetractionComposite V h adj f
  let q := leftClovLRetractionQ V h adj f
  let raw := adj.homEquiv B f q
  have hd : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).map raw ≫ adj.counit.app f = q := by
    simpa only [raw, Adjunction.homEquiv_counit] using (adj.homEquiv B f).symm_apply_apply q
  have hc : leftClovLRetractionC V h adj f ≫ raw = (leftClovLValueIso V h adj f).inv := by
    apply (adj.homEquiv (leftClovLValue V h adj f) f).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hd]
    exact (leftClovLRetractionC_Q V h adj f).trans (leftClovLValue_counit V h adj f).symm
  change leftClovLRetractionC V h adj f ≫ (raw ≫ (leftClovLValueIso V h adj f).hom) = 𝟙 _
  rw [← Category.assoc, hc, Iso.inv_hom_id]

private lemma leftClovLRetractionJ_retraction
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetractionJ V h adj f ≫ leftClovLRetraction V h adj f =
      𝟙 (leftClovLValue V h adj f).fst.right := by
  let _ := h.isWeakFactorizationSystem
  have hr := congrArg (fun φ => φ.fst.right) (leftClovLRetractionC_retraction V h adj f)
  change (leftClovLRetractionC V h adj f).fst.right ≫
    (leftClovLValueHom V h adj (leftClovLRetractionQ V h adj f)).fst.right = 𝟙 _ at hr
  rw [leftClovLRetractionC, leftCompositeHom_right] at hr
  exact hr

private lemma leftNormalizedCounit_homMk
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    clovLLeftLiftedCounitHom V (F := h.functorialFactorizationData) adj f =
      (CategoryTheory.Arrow.homMk (𝟙 _)
        ((clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f)
        ((Category.id_comp _).trans
          (clovL_leftLifted_fac_app V (F := h.functorialFactorizationData) adj f).symm) :
        CategoryTheory.Arrow.mk ((clovLLeftLiftedI V
          (F := h.functorialFactorizationData) adj).app f) ⟶ f) := by
  apply CategoryTheory.Arrow.hom_ext
  · simp only [clovLLeftLiftedCounitHom_left, CategoryTheory.Arrow.homMk_left,
      CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.leftFunc_obj]
  · simp only [clovLLeftLiftedCounitHom_right, CategoryTheory.Arrow.homMk_right]

private lemma leftClovLRetraction_p
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetraction V h adj f ≫ (clovLLeftLiftedP V
      (F := h.functorialFactorizationData) adj).app f =
        (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app
          (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
            (F := h.functorialFactorizationData) adj).app f)) := by
  have hp := congrArg CategoryTheory.Arrow.Hom.right
    (leftClovLValueHom_counit V h adj (leftClovLRetractionQ V h adj f))
  rw [leftNormalizedCounit_homMk] at hp
  -- Strict projection and arrow composition compute on components.
  change (leftClovLValueHom V h adj (leftClovLRetractionQ V h adj f)).fst.right ≫
    (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f =
      (leftClovLRetractionQ V h adj f).right at hp
  rw [leftClovLRetractionQ_right] at hp
  exact hp

private noncomputable abbrev leftClovLRetractionNatural
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj
        (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
          (F := h.functorialFactorizationData) adj).app f)) ⟶
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj f :=
  leftClovLRetraction V h adj f

private lemma leftClovLRetractionJNatural_retraction
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetractionJNatural V h adj f ≫ leftClovLRetractionNatural V h adj f =
      𝟙 ((G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
        (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj f) :=
  leftClovLRetractionJ_retraction V h adj f

private lemma leftClovLRetractionJNatural_retraction_value
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetractionJNatural V h adj f ≫ leftClovLRetraction V h adj f =
      𝟙 ((G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
        (ClovL.forget h.functorialFactorizationData) ⋙ CategoryTheory.Arrow.rightFunc).obj f) :=
  leftClovLRetractionJ_retraction V h adj f

private lemma leftClovLRetractionNatural_p
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    leftClovLRetractionNatural V h adj f ≫ (clovLLeftLiftedP V
      (F := h.functorialFactorizationData) adj).app f =
        (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app
          (CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
            (F := h.functorialFactorizationData) adj).app f)) :=
  leftClovLRetraction_p V h adj f

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

private noncomputable abbrev leftLiftedClovL
    {A B : K} (ℓ : A ⟶ B) (hℓ : (L.inverseImage V) ℓ) :
    StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData) := by
  let _ := h.isWeakFactorizationSystem
  exact ⟨CategoryTheory.Arrow.mk ℓ,
    ClovL.ofLeftClass h.functorialFactorizationData (V.map ℓ) hℓ, rfl⟩

/-- For an accessible weak factorization system and the given projection adjunction, the
second factor of the lifted cloven factorization has the right lifting property against every
morphism in `L.inverseImage V`. -/
lemma clovLLeftLiftedP_rlp
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (L.inverseImage V).rlp ((clovLLeftLiftedP V
      (F := h.functorialFactorizationData) adj).app f) := by
  let _ := h.isWeakFactorizationSystem
  intro A B ℓ hℓ
  refine ⟨fun {a b} sq => ?_⟩
  let g := CategoryTheory.Arrow.mk ((clovLLeftLiftedP V
    (F := h.functorialFactorizationData) adj).app f)
  let q : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).obj (leftLiftedClovL V h ℓ hℓ) ⟶ g :=
    CategoryTheory.Arrow.homMk a b sq.w
  let d := leftClovLValueHom V h adj q
  have hd := leftClovLValueHom_counit V h adj q
  have hdl := congrArg CategoryTheory.Arrow.Hom.left hd
  have hdr := congrArg CategoryTheory.Arrow.Hom.right hd
  rw [leftNormalizedCounit_homMk] at hdl
  rw [leftNormalizedCounit_homMk] at hdr
  -- Strict projection and arrow composition compute on components.
  change d.fst.left ≫ 𝟙 _ = a at hdl
  change d.fst.right ≫ (clovLLeftLiftedP V
    (F := h.functorialFactorizationData) adj).app g = b at hdr
  rw [Category.comp_id] at hdl
  have htop : ℓ ≫ d.fst.right = a ≫ leftClovLRetractionJNatural V h adj f := by
    have hw := d.fst.w
    change d.fst.left ≫ leftClovLRetractionJNatural V h adj f = ℓ ≫ d.fst.right at hw
    rw [hdl] at hw
    exact hw.symm
  refine CommSq.HasLift.mk' ⟨d.fst.right ≫ leftClovLRetraction V h adj f, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k =>
      k ≫ leftClovLRetraction V h adj f) htop).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun k => a ≫ k)
          (leftClovLRetractionJNatural_retraction_value V h adj f)).trans (Category.comp_id _))))
  · exact (Category.assoc _ _ _).trans ((congrArg (fun k => d.fst.right ≫ k)
      (leftClovLRetraction_p V h adj f)).trans hdr)

/-- For an accessible weak factorization system `(L, R)` and the given projection
adjunction, the functorial factorization of `(L.inverseImage V, (L.inverseImage V).rlp)` whose
first and second factors are the lifted cloven factorization maps. -/
-- Exposed for the map-statement exception: these computation types use the middle functor.
@[expose]
noncomputable def leftLiftedFactorization
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) :
    FunctorialFactorizationData (L.inverseImage V) (L.inverseImage V).rlp where
  Z := G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
    (ClovL.forget h.functorialFactorizationData) ⋙ Arrow.rightFunc
  i := clovLLeftLiftedI V (F := h.functorialFactorizationData) adj
  p := clovLLeftLiftedP V (F := h.functorialFactorizationData) adj
  fac := by ext f; exact clovL_leftLifted_fac_app V (F := h.functorialFactorizationData) adj f
  hi := clovLLeftLiftedI_mem V h adj
  hp := clovLLeftLiftedP_rlp V h adj

/-- The middle object of `leftLiftedFactorization` at `f` is the right endpoint of the
first projection of `G.obj f`. -/
@[simp] lemma leftLiftedFactorization_Z_obj
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftLiftedFactorization V h adj).Z.obj f =
      ((StrictCategoricalPullback.π₁ V.mapArrow
        (ClovL.forget h.functorialFactorizationData)).obj (G.obj f)).right := by
  simp only [leftLiftedFactorization, Functor.comp_obj, Arrow.rightFunc_obj]

/-- On a square `φ`, the middle-object map of `leftLiftedFactorization` is the right
component of the first projection of `G.map φ`. -/
@[simp] lemma leftLiftedFactorization_Z_map
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G)
    {f g : Arrow K} (φ : f ⟶ g) : (leftLiftedFactorization V h adj).Z.map φ =
      ((StrictCategoricalPullback.π₁ V.mapArrow
        (ClovL.forget h.functorialFactorizationData)).map (G.map φ)).right := by
  simp only [leftLiftedFactorization, Functor.comp_map, Arrow.rightFunc_map]

/-- The first factor of `leftLiftedFactorization` is the first factor of the underlying
lifted cloven factorization. -/
@[simp] lemma leftLiftedFactorization_i_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftLiftedFactorization V h adj).i.app f =
      (clovLLeftLiftedI V (F := h.functorialFactorizationData) adj).app f := by
  simp only [leftLiftedFactorization]

/-- The second factor of `leftLiftedFactorization` is the second factor of the underlying
lifted cloven factorization. -/
@[simp] lemma leftLiftedFactorization_p_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) (f : Arrow K) :
    (leftLiftedFactorization V h adj).p.app f =
      (clovLLeftLiftedP V (F := h.functorialFactorizationData) adj).app f := by
  simp only [leftLiftedFactorization]

/-- For an accessible weak factorization system and the given projection adjunction, the
left-lifted pair `(L.inverseImage V, (L.inverseImage V).rlp)` has factorizations. -/
theorem leftLiftedHasFactorization
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) :
    HasFactorization (L.inverseImage V) (L.inverseImage V).rlp :=
  ⟨fun f => ⟨(leftLiftedFactorization V h adj).factorizationData f⟩⟩

include h

/-- For an accessible weak factorization system `(L, R)`, a left adjoint `V`, and the given
projection adjunction, the pair `(L.inverseImage V, (L.inverseImage V).rlp)` is a weak
factorization system. -/
theorem isWeakFactorizationSystem_leftLifted_of_adjunction [V.IsLeftAdjoint]
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⊣ G) :
    IsWeakFactorizationSystem (L.inverseImage V) (L.inverseImage V).rlp := by
  let _ := h.isWeakFactorizationSystem
  exact
    { rlp := rfl
      llp := leftLifted_llp_rlp L R V
      hasFactorization := leftLiftedHasFactorization V h adj }

/-- For an accessible weak factorization system on a locally presentable category and a left
adjoint `V`, the functorial factorization of the left-lifted pair obtained from the chosen
projection adjunction. -/
noncomputable def leftLiftedFactorizationChosen [IsLocallyPresentable.{w} K]
    [V.IsLeftAdjoint] : FunctorialFactorizationData (L.inverseImage V) (L.inverseImage V).rlp := by
  letI := isLeftAdjoint_clovL_leftLifted_π₁ V h
  exact leftLiftedFactorization V h (Adjunction.ofIsLeftAdjoint
    (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)))

include h

/-- For an accessible weak factorization system, a locally presentable category `K`, and a
left adjoint `V`, the left-lifted pair has factorizations. -/
theorem leftLiftedHasFactorizationChosen [IsLocallyPresentable.{w} K]
    [V.IsLeftAdjoint] : HasFactorization (L.inverseImage V) (L.inverseImage V).rlp :=
  ⟨fun f => ⟨(leftLiftedFactorizationChosen V h).factorizationData f⟩⟩

/-- For an accessible weak factorization system `(L, R)`, a locally presentable category `K`,
and a left adjoint `V`, the left-lifted pair is a weak factorization system. -/
theorem isWeakFactorizationSystem_leftLifted_of_isLocallyPresentable [IsLocallyPresentable.{w} K]
    [V.IsLeftAdjoint] : IsWeakFactorizationSystem (L.inverseImage V) (L.inverseImage V).rlp := by
  let _ := h.isWeakFactorizationSystem
  exact
    { rlp := rfl
      llp := leftLifted_llp_rlp L R V
      hasFactorization := leftLiftedHasFactorizationChosen V h }

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open CategoryTheory.Limits FunctorialFactorizationData

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {C : Type u₂} [Category.{v₁} K] [Category.{v₂} C]
  {L R : MorphismProperty C} (h : IsAccessibleWFS.{w} L R)

include h

/-- For an accessible weak factorization system on `C`, a locally presentable category `K`, and
a left adjoint `V : K ⥤ C`, the left-lifted pair is an accessible weak factorization system. -/
theorem isAccessibleWFS_leftLifted [IsLocallyPresentable.{w} K]
    (V : K ⥤ C) [V.IsLeftAdjoint] :
    IsAccessibleWFS.{w} (L.inverseImage V) (L.inverseImage V).rlp := by
  let _ : IsLocallyPresentable.{w} C := h.isLocallyPresentable
  let _ : IsLocallyPresentable.{w} (StrictCategoricalPullback V.mapArrow
      (ClovL.forget h.functorialFactorizationData)) :=
    isLocallyPresentable_clovL_leftLifted V h
  let _ : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).IsLeftAdjoint :=
    isLeftAdjoint_clovL_leftLifted_π₁ V h
  let _ : PreservesColimitsOfSize.{w, w} (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)) :=
    (Adjunction.ofIsLeftAdjoint _).leftAdjoint_preservesColimits
  let _ : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).IsAccessible.{w} :=
    Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0
  let _ : (StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).rightAdjoint.IsAccessible.{w} :=
    Functor.isAccessible_of_isRightAdjoint _
  refine IsAccessibleWFS.of inferInstance
    (isWeakFactorizationSystem_leftLifted_of_isLocallyPresentable V h)
    (leftLiftedFactorizationChosen V h) ?_
  -- The chosen factorization's middle functor is this exact composite.
  change ((StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData)).rightAdjoint ⋙
    StrictCategoricalPullback.π₁ V.mapArrow
      (ClovL.forget h.functorialFactorizationData) ⋙ Arrow.rightFunc).IsAccessible.{w}
  infer_instance

end CategoryTheory.MorphismProperty
