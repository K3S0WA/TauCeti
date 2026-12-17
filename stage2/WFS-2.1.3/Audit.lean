/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Accessibility of the small-object middle-object functor

This is a standalone candidate for WeakFactorizationSystems §2.1.3. General auxiliary
accessibility lemmas are candidates for their indicated mathematical homes; they are not
roadmap-specific wrappers around the conclusion.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

namespace SmallObject

open MorphismProperty

variable {C : Type u} [Category.{v} C]

section AccessibleColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {K : Type u₃} [Category.{v₃} K] (F : K ⥤ D ⥤ E)

/-- The isomorphism induced by preservation of a colimit at each vertex of a diagram of
functors. -/
noncomputable def Functor.colimitPreservePointIso {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit (F ⋙ (evaluation D E).obj (colimit G)) ≅
      colimit ((F ⋙ (Functor.whiskeringLeft J D E).obj G) ⋙ colim) := by
  let e : F ⋙ (evaluation D E).obj (colimit G) ≅
      (F ⋙ (Functor.whiskeringLeft J D E).obj G) ⋙ colim :=
    NatIso.ofComponents (fun k ↦ preservesColimitIso (F.obj k) G) (by
      intro k k' φ
      rw [← cancel_epi (preservesColimitIso (F.obj k) G).inv]
      apply colimit.hom_ext
      intro j
      simp [ι_preservesColimitIso_hom])
  exact HasColimit.isoOfNatIso e

/-- The last interchange step, from the pointwise colimit of the precomposed diagram to
the colimit of the composite diagram. -/
noncomputable def Functor.colimitPointwiseIso {J : Type w} [Category.{w} J]
    [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E] (G : J ⥤ D) :
    colimit ((F ⋙ (Functor.whiskeringLeft J D E).obj G).flip ⋙ colim) ≅
      colimit (G ⋙ colimit F) :=
  HasColimit.isoOfNatIso
    ((colimitFlipIsoCompColim (F ⋙ (Functor.whiskeringLeft J D E).obj G).flip).symm ≪≫
      colimitCompWhiskeringLeftIsoCompColimit F G)

/-- Interchange of a pointwise colimit of functors with a colimit in their common source. -/
noncomputable def Functor.colimitPostIso {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    (colimit F).obj (colimit G) ≅ colimit (G ⋙ colimit F) :=
  colimitObjIsoColimitCompEvaluation F (colimit G) ≪≫
    Functor.colimitPreservePointIso F G ≪≫
    (colimitFlipCompColimIsoColimitCompColim
      ((F ⋙ (Functor.whiskeringLeft J D E).obj G))).symm ≪≫
    Functor.colimitPointwiseIso F G

/-- The interchange isomorphism is the canonical comparison morphism. -/
lemma Functor.colimitPostIso_hom {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit.post G (colimit F) = (Functor.colimitPostIso F G).inv := by
  rw [← cancel_mono (Functor.colimitPostIso F G).hom]
  simp only [Iso.inv_hom_id]
  apply colimit.hom_ext
  intro j
  simp [Functor.colimitPostIso, Functor.colimitPreservePointIso]
  rw [← colimit_map_colimitObjIsoColimitCompEvaluation_hom_assoc]
  rw [← cancel_mono (Functor.colimitPointwiseIso F G).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp [Functor.colimitPointwiseIso, colimitCompWhiskeringLeftIsoCompColimit]
  rw [← cancel_mono (colimitFlipCompColimIsoColimitCompColim
    (F ⋙ (Functor.whiskeringLeft J D E).obj G)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Functor.colimitPreservePointIso F G).inv]
  apply colimit.hom_ext
  intro k
  simp [Functor.flip_flip]
  rw [colimitFlipCompColimIsoColimitCompColim_ι_ι_hom_assoc]
  simp

/-- A pointwise colimit of `κ`-accessible functors is `κ`-accessible. This is a candidate for
`Mathlib.CategoryTheory.Presentable.Basic`. -/
lemma Functor.isCardinalAccessible_colimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K E] [HasColimitsOfSize.{w, w} E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] :
    (colimit F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have (k : K) := Functor.preservesColimitsOfShape_of_isCardinalAccessible (F.obj k) κ J
  apply PreservesColimit.mk'
  intro hG
  have : IsIso (colimit.post G (colimit F)) := by
    rw [Functor.colimitPostIso_hom]
    infer_instance
  exact preservesColimit_of_isIso_post (G := colimit F) (F := G)

/-- Any colimit cocone of `κ`-accessible functors has a `κ`-accessible point. -/
lemma Functor.isCardinalAccessible_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K E] [HasColimitsOfSize.{w, w} E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ := by
  have : (colimit F).IsCardinalAccessible κ := Functor.isCardinalAccessible_colimit F κ
  exact Functor.isCardinalAccessible_of_natIso (F := colimit F) (G := c.pt)
    (hc.coconePointUniqueUpToIso (colimit.isColimit F)).symm κ

end AccessibleColimits

section SquareRepresentables

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ]

/-- Shrinking a covariant representable to universe `w` preserves its accessibility class. -/
lemma isCardinalAccessible_shrinkCoyoneda_obj (X : C) [IsCardinalPresentable X κ] :
    (shrinkCoyoneda.{w}.obj (op X)).IsCardinalAccessible κ := by
  have h₁ : (coyoneda.obj (op X) ⋙ uliftFunctor.{w, v}).IsCardinalAccessible κ :=
    inferInstance
  have h₂ := Functor.isCardinalAccessible_of_natIso
    (shrinkCoyonedaObjCompUliftFunctorIso.{w, v} (op X)).symm κ
  refine ⟨fun J _ _ ↦ ?_⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (shrinkCoyoneda.{w}.obj (op X) ⋙ uliftFunctor.{v, w}) κ J
  exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

/-- An arrow is presentable when its source and target are presentable. -/
lemma isCardinalPresentable_arrowMk {X Y : C} (f : X ⟶ Y)
    [IsCardinalPresentable X κ] [IsCardinalPresentable Y κ] :
    IsCardinalPresentable (Arrow.mk f) κ :=
  (Comma.isCardinalPresentable_iff κ (Arrow.mk f)).2
    ⟨inferInstanceAs (IsCardinalPresentable X κ),
      inferInstanceAs (IsCardinalPresentable Y κ)⟩

end SquareRepresentables

section OneStep

universe uι

variable {ι : Type uι} [Small.{w} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i)
  [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]

/-- Arrow categories inherit local smallness from the base category. The specialized instance is
needed because `Arrow C` is not unfolded by instance synthesis to `Comma (𝟭 C) (𝟭 C)`. -/
instance arrow_locallySmall : LocallySmall.{w} (Arrow C) :=
  inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))

/-- A small-model representable for arrows from one generator to a variable arrow. -/
noncomputable abbrev squareRepresentable (i : ι) : Arrow C ⥤ Type w :=
  shrinkCoyoneda.{w}.obj (op (Arrow.mk (f i)))

omit [Small.{w} ι] [HasColimitsOfSize.{w, w} C] in
/-- The representable of generator squares acts by postcomposition on an unshrunken square. -/
lemma squareRepresentable_map {π π' : Arrow C} (i : ι) (τ : π ⟶ π')
    (g : Arrow.mk (f i) ⟶ π) :
    (squareRepresentable f i).map τ ((equivShrink.{w} _) g) =
      (equivShrink.{w} _) (g ≫ τ) :=
  shrinkYoneda_map_app_shrinkYonedaObjObjEquiv_symm.{w} g τ

/-- A `w`-small index type has discrete coproducts in a `w`-cocomplete category. -/
noncomputable instance hasColimitsOfShape_discrete_index :
    HasColimitsOfShape (Discrete ι) C :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} ι)).symm

/-- The coproduct of copies of a family of objects indexed by shrunken square types. -/
noncomputable abbrev cellCoproduct (X : ι → C) : Arrow C ⥤ C :=
  ∐ fun i : ι ↦ squareRepresentable f i ⋙
    sigmaConst.{w}.obj (X i)

/-- Square types are `w`-small, so `w`-cocomplete categories have coproducts indexed by them. -/
noncomputable instance hasColimitsOfShape_functorObjIndex (π : Arrow C) :
    HasColimitsOfShape (Discrete (FunctorObjIndex f π.hom)) C := by
  let _ : Small.{w} (FunctorObjIndex f π.hom) := inferInstance
  exact hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} _)).symm

/-- The pointwise coproduct instances needed by `SmallObject.functor`, packaged over every arrow. -/
noncomputable instance hasColimitsOfShape_functorObjIndex_arrows {X S : C} (πX : X ⟶ S) :
    HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C :=
  hasColimitsOfShape_functorObjIndex f (Arrow.mk πX)

namespace FunctorObjIndex

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
/-- Equality of square indices is determined by their generator and boundary maps. -/
lemma ext {π : Arrow C} {i : ι} {t₁ t₂ : A i ⟶ π.left} {b₁ b₂ : B i ⟶ π.right}
    {w₁ : t₁ ≫ π.hom = f i ≫ b₁} {w₂ : t₂ ≫ π.hom = f i ≫ b₂}
    (ht : t₁ = t₂) (hb : b₁ = b₂) :
    (FunctorObjIndex.mk i t₁ b₁ w₁ : FunctorObjIndex f π.hom) =
      FunctorObjIndex.mk i t₂ b₂ w₂ := by
  subst ht
  subst hb
  rfl

/-- Postcomposition of an arrow morphism with a commutative square. -/
abbrev map {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    FunctorObjIndex f π'.hom :=
  FunctorObjIndex.mk x.i (x.t ≫ τ.left) (x.b ≫ τ.right) (by simp)

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
@[simp]
lemma map_id {π : Arrow C} (x : FunctorObjIndex f π.hom) : map f (𝟙 π) x = x := by
  apply FunctorObjIndex.ext <;> simp

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
lemma map_comp {π π' π'' : Arrow C} (τ : π ⟶ π') (τ' : π' ⟶ π'')
    (x : FunctorObjIndex f π.hom) :
    map f τ' (map f τ x) = map f (τ ≫ τ') x := by
  apply FunctorObjIndex.ext <;> simp [map, Category.assoc]

end FunctorObjIndex

/-- The coproduct underlying either vertex of `SmallObject.functorObj`, bundled as a functor. -/
noncomputable abbrev squareCoproduct (X : ι → C) : Arrow C ⥤ C where
  obj π := ∐ fun x : FunctorObjIndex f π.hom ↦ X x.i
  map {π π'} (τ : π ⟶ π') := Sigma.map' (FunctorObjIndex.map f τ)
    (fun x : FunctorObjIndex f π.hom ↦ 𝟙 (X x.i))
  map_id π := by
    have h : FunctorObjIndex.map f (𝟙 π) = id := funext (FunctorObjIndex.map_id f)
    convert Sigma.map'_id_id (f := fun x : FunctorObjIndex f π.hom ↦ X x.i) using 1
    congr 1
  map_comp {π π' π''} τ τ' := by
    have h : FunctorObjIndex.map f (τ ≫ τ') =
        FunctorObjIndex.map f τ' ∘ FunctorObjIndex.map f τ := by
      funext x
      exact (FunctorObjIndex.map_comp f τ τ' x).symm
    convert (Sigma.map'_comp_map' (f := fun x : FunctorObjIndex f π''.hom ↦ X x.i)
      (g := fun x : FunctorObjIndex f π'.hom ↦ X x.i)
      (h := fun x : FunctorObjIndex f π.hom ↦ X x.i)
      (FunctorObjIndex.map f τ') (FunctorObjIndex.map f τ) (fun _ ↦ 𝟙 _)
        (fun _ ↦ 𝟙 _)).symm
    simp

/-- The source coproduct is definitionally the one in Mathlib's one-step construction. -/
lemma squareCoproduct_map_eq_functorMapSrc {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f A).map τ = functorMapSrc f τ := rfl

/-- The target coproduct is definitionally the one in Mathlib's one-step construction. -/
lemma squareCoproduct_map_eq_functorMapTgt {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f B).map τ = functorMapTgt f τ := rfl

/-- The type of shrunken arrows from the generators to `π` is equivalent to the square-index
 type used by the small-object construction. -/
noncomputable abbrev squaresEquiv (π : Arrow C) :
    (Σ i : ι, (squareRepresentable f i).obj π) ≃
      FunctorObjIndex f π.hom where
  toFun z :=
    let g := (equivShrink _).symm z.2
    { i := z.1, t := g.left, b := g.right, w := g.w }
  invFun x := ⟨x.i, equivShrink _ (Arrow.homMk x.t x.b x.w)⟩
  left_inv z := by
    rcases z with ⟨i, h⟩
    obtain ⟨h, rfl⟩ := (equivShrink _).surjective h
    cases h
    dsimp
    congr 1
    apply_fun (equivShrink.{w, v} (Arrow.mk (f i) ⟶ π)).symm
    simp only [Equiv.symm_apply_apply]
    apply Arrow.hom_ext <;> simp
  right_inv x := by
    cases x
    apply FunctorObjIndex.ext <;> simp only [Equiv.symm_apply_apply,
      Arrow.homMk_left, Arrow.homMk_right]

/-- Evaluation of the accessibility-friendly coproduct is isomorphic to the coproduct used
by Mathlib's one-step construction. -/
noncomputable def cellCoproductObjIso (X : ι → C) (π : Arrow C) :
    (cellCoproduct f X).obj π ≅ ∐ fun x : FunctorObjIndex f π.hom ↦ X x.i :=
  sigmaObjIso (fun i : ι ↦ squareRepresentable f i ⋙
      sigmaConst.{w}.obj (X i)) π ≪≫
    sigmaSigmaIso (fun i : ι ↦ (squareRepresentable f i).obj π)
      (fun i _ ↦ X i) ≪≫
    Sigma.reindex (squaresEquiv f π) (fun x : FunctorObjIndex f π.hom ↦ X x.i)

/-- The comparison isomorphism sends each coproduct injection to the injection indexed by the
corresponding generator square. -/
@[simp]
lemma ι_cellCoproductObjIso_hom (X : ι → C) (π : Arrow C) (i : ι)
    (h : (squareRepresentable f i).obj π) :
    Sigma.ι (fun _ : (squareRepresentable f i).obj π ↦ X i) h ≫
      (Sigma.ι (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i)) i).app π ≫
        (cellCoproductObjIso f X π).hom =
      Sigma.ι (fun x : FunctorObjIndex f π.hom ↦ X x.i)
        (squaresEquiv f π ⟨i, h⟩) := by
  simp [cellCoproductObjIso, sigmaSigmaIso_hom]
  exact Sigma.ι_reindex_hom (squaresEquiv f π) (fun x : FunctorObjIndex f π.hom ↦ X x.i)
    ⟨i, h⟩

/-- Reassociated form of `ι_cellCoproductObjIso_hom`. -/
@[simp]
lemma ι_cellCoproductObjIso_hom_assoc (X : ι → C) (π : Arrow C) (i : ι)
    (h : (squareRepresentable f i).obj π) {Z : C}
    (q : (∐ fun x : FunctorObjIndex f π.hom ↦ X x.i) ⟶ Z) :
    Sigma.ι (fun _ : (squareRepresentable f i).obj π ↦ X i) h ≫
      (Sigma.ι (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i)) i).app π ≫
        (cellCoproductObjIso f X π).hom ≫ q =
      Sigma.ι (fun x : FunctorObjIndex f π.hom ↦ X x.i)
        (squaresEquiv f π ⟨i, h⟩) ≫ q := by
  simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ q)
    (ι_cellCoproductObjIso_hom f X π i h)

/-- The accessibility-friendly and original coproducts are naturally isomorphic. -/
noncomputable def cellCoproductIso (X : ι → C) :
    cellCoproduct f X ≅ squareCoproduct f X :=
  NatIso.ofComponents (cellCoproductObjIso f X) (by
    intro π π' τ
    rw [← cancel_epi (sigmaObjIso (fun i : ι ↦ squareRepresentable f i ⋙
      sigmaConst.{w}.obj (X i)) π).inv]
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro h
    simp only [ι_comp_sigmaObjIso_inv_assoc, ← NatTrans.naturality_assoc]
    simp only [Functor.comp_map, sigmaConst_obj_map, Sigma.ι_comp_map'_assoc,
      Category.id_comp, ι_cellCoproductObjIso_hom, ι_cellCoproductObjIso_hom_assoc,
      Sigma.ι_comp_map']
    congr 1
    obtain ⟨g, rfl⟩ := (equivShrink.{w, v} (Arrow.mk (f i) ⟶ π)).surjective h
    rw [squareRepresentable_map]
    apply FunctorObjIndex.ext <;>
      simp [squaresEquiv])


/-- The family of upper maps in the one-step pushouts is natural. -/
noncomputable def squareCoproductTop : squareCoproduct f A ⟶ Arrow.leftFunc where
  app π := functorObjTop f π.hom
  naturality _ _ τ := functorMapSrc_functorObjTop f τ

/-- The coproduct of the generating morphisms is natural in the lifting square. -/
noncomputable def squareCoproductLeft : squareCoproduct f A ⟶ squareCoproduct f B where
  app π := functorObjLeft f π.hom
  naturality _ _ τ := (functorMap_comm f τ).symm

/-- The lower map from the source of an arrow to its one-step middle object. -/
noncomputable def oneStepInl : Arrow.leftFunc ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ιFunctorObj f π.hom
  naturality _ _ τ := (ιFunctorObj_naturality f τ).symm

/-- The target-coproduct inclusion is natural in the lifting square. -/
lemma ρFunctorObj_naturality {S T X Y : C} {πX : X ⟶ S} {πY : Y ⟶ T}
    (τ : Arrow.mk πX ⟶ Arrow.mk πY) :
    ρFunctorObj f πX ≫ functorMap f τ = functorMapTgt f τ ≫ ρFunctorObj f πY := by
  simp [functorMap, pushout.map, ρFunctorObj]

/-- The lower map from the target square coproduct to the one-step middle object. -/
noncomputable def oneStepInr : squareCoproduct f B ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ρFunctorObj f π.hom
  naturality _ _ τ := (ρFunctorObj_naturality f τ).symm

/-- The one-step middle-object functor is the pointwise pushout of the two square coproducts. -/
noncomputable def oneStepPushoutCocone :
    PushoutCocone (squareCoproductTop f) (squareCoproductLeft f) :=
  PushoutCocone.mk (oneStepInl f) (oneStepInr f) (by
    apply NatTrans.ext
    funext π
    exact functorObj_comm f π.hom)

/-- The one-step pushout cocone is a colimit because it is a pushout at every arrow. -/
noncomputable def isColimitOneStepPushoutCocone :
    IsColimit (oneStepPushoutCocone f) := by
  apply evaluationJointlyReflectsColimits
  intro π
  apply (PushoutCocone.isColimitMapCoconeEquiv _ _).2
  exact (functorObj_isPushout f π.hom).isColimit


end OneStep

section AccessibleOneStep

variable {ι : Type uι} [Small.{w} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i)
  [HasColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{w} C κ]
  [∀ i, IsCardinalPresentable (A i) κ] [∀ i, IsCardinalPresentable (B i) κ]

/-- The square coproduct of copies of a fixed family is accessible when both endpoints of every
generating morphism are presentable. -/
lemma isCardinalAccessible_cellCoproduct (X : ι → C) :
    (cellCoproduct f X).IsCardinalAccessible κ := by
  let _ (i : ι) : IsCardinalPresentable (Arrow.mk (f i)) κ :=
    isCardinalPresentable_arrowMk κ (f i)
  let _ (i : ι) : (squareRepresentable f i).IsCardinalAccessible κ :=
    isCardinalAccessible_shrinkCoyoneda_obj κ _
  have (k : Discrete ι) :
      ((Discrete.functor (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i))).obj k).IsCardinalAccessible κ := by
    dsimp
    infer_instance
  exact Functor.isCardinalAccessible_colimit (Discrete.functor
    (fun i : ι ↦ squareRepresentable f i ⋙ sigmaConst.{w}.obj (X i))) κ

/-- The coproduct used by the small-object one-step construction is accessible. -/
lemma isCardinalAccessible_squareCoproduct (X : ι → C) :
    (squareCoproduct f X).IsCardinalAccessible κ := by
  have := isCardinalAccessible_cellCoproduct f κ X
  exact Functor.isCardinalAccessible_of_natIso (cellCoproductIso f X) κ

/-- The one-step middle-object functor is accessible when both endpoints of all generators are
presentable at the same regular cardinal. -/
lemma isCardinalAccessible_oneStepCompLeft :
    (functor f ⋙ Arrow.leftFunc).IsCardinalAccessible κ := by
  let F := span (squareCoproductTop f) (squareCoproductLeft f)
  have (k : WalkingSpan) : (F.obj k).IsCardinalAccessible κ := by
    rcases k with (_ | ⟨(_ | _)⟩)
    · dsimp [F]
      exact isCardinalAccessible_squareCoproduct f κ A
    · dsimp [F]
      infer_instance
    · dsimp [F]
      exact isCardinalAccessible_squareCoproduct f κ B
  exact Functor.isCardinalAccessible_of_isColimit
    (F := span (squareCoproductTop f) (squareCoproductLeft f))
    (c := oneStepPushoutCocone f) (isColimitOneStepPushoutCocone f) κ

/-- The whole one-step endofunctor on arrows is accessible. -/
lemma isCardinalAccessible_oneStep : (functor f).IsCardinalAccessible κ := by
  have h := isCardinalAccessible_oneStepCompLeft f κ
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (functor f ⋙ Arrow.leftFunc) κ J
  apply PreservesColimit.mk'
  intro hG
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩
  · exact isColimitOfPreserves (functor f ⋙ Arrow.leftFunc) hc
  · -- The right projection of the one-step cocone is the original right cocone by definition.
    change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

end AccessibleOneStep


section IterationAccessibility

variable (I : MorphismProperty C) (κ κ' : Cardinal.{w}) [Fact κ.IsRegular]
  [OrderBot κ.ord.ToType] [I.IsCardinalForSmallObjectArgument κ]
  [Fact κ'.IsRegular] [IsCardinalAccessibleCategory.{w} C κ']
  [HasColimitsOfSize.{w, w} C]
  [∀ f : I.toSet, IsCardinalPresentable f.val.left κ']
  [∀ f : I.toSet, IsCardinalPresentable f.val.right κ']

/-- Arrow categories inherit `w`-sized colimits pointwise. -/
noncomputable instance arrow_hasColimitsOfSize :
    HasColimitsOfSize.{w, w} (Arrow C) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Every stage of the small-object iteration is accessible. -/
lemma isCardinalAccessible_iterationFunctor_obj (j : κ.ord.ToType) :
    ((iterationFunctor I κ).obj j).IsCardinalAccessible κ' := by
  let _ : I.IsSmall.{w} := isSmall I κ
  let _ := hasIterationOfShape I κ
  have hone : (functor I.homFamily).IsCardinalAccessible κ' :=
    isCardinalAccessible_oneStep I.homFamily κ'
  let _ : (iterationFunctor I κ).IsWellOrderContinuous :=
    SuccStruct.instIsWellOrderContinuousIterationFunctor (succStruct I κ) κ.ord.ToType
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
      obtain rfl := hj.eq_bot
      let e : (iterationFunctor I κ).obj ⊥ ≅ 𝟭 (Arrow C) :=
        (succStruct I κ).iterationFunctorObjBotIso κ.ord.ToType
      exact Functor.isCardinalAccessible_of_natIso e.symm κ'
  | succ j hj ih =>
      let e : (iterationFunctor I κ).obj (Order.succ j) ≅
          (iterationFunctor I κ).obj j ⋙ functor I.homFamily :=
        (succStruct I κ).iterationFunctorObjSuccIso j hj
      exact Functor.isCardinalAccessible_of_natIso e.symm κ'
  | isSuccLimit j hj ih =>
      let c := (Set.principalSegIio j).cocone (iterationFunctor I κ)
      have (k : Set.Iio j) :
          (((Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I κ).obj
            k).IsCardinalAccessible κ' := ih k.val k.property
      exact Functor.isCardinalAccessible_of_isColimit
        (F := (Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I κ)
        (c := c) ((iterationFunctor I κ).isColimitOfIsWellOrderContinuous j hj) κ'

/-- The full small-object iteration is accessible. -/
lemma isCardinalAccessible_iteration :
    (iteration I κ).IsCardinalAccessible κ' := by
  let _ : I.IsSmall.{w} := isSmall I κ
  let _ := hasIterationOfShape I κ
  let c := (succStruct I κ).iterationCocone κ.ord.ToType
  have (j : κ.ord.ToType) :
      (((succStruct I κ).iterationFunctor κ.ord.ToType).obj j).IsCardinalAccessible κ' :=
    isCardinalAccessible_iterationFunctor_obj I κ κ' j
  exact Functor.isCardinalAccessible_of_isColimit
    (F := (succStruct I κ).iterationFunctor κ.ord.ToType) (c := c)
    ((succStruct I κ).isColimitIterationCocone κ.ord.ToType) κ'

/-- The left projection of the full small-object iteration is accessible. -/
lemma isCardinalAccessible_iterationCompLeft :
    (iteration I κ ⋙ Arrow.leftFunc).IsCardinalAccessible κ' := by
  have := isCardinalAccessible_iteration I κ κ'
  infer_instance

end IterationAccessibility

end SmallObject

section UniformPresentability

/-- In a locally presentable category, there is one regular cardinal at which the category is
accessible and every object in a given small family is presentable. -/
lemma exists_isCardinalAccessibleCategory_and_isCardinalPresentable
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    {ι : Type*} [Small.{w} ι] (X : ι → C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory C κ ∧ ∀ i, IsCardinalPresentable (X i) κ := by
  obtain ⟨κ₀, hκ₀, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  choose κ hκ hX using fun i ↦ Functor.IsAccessible.exists_cardinal (coyoneda.obj (op (X i)))
  obtain ⟨κ₁, hκ₁, hκκ₁⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun i ↦ (κ i).ord.ToType)
  let _ : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ₂, hκ₂, hκ₀κ₂, hκ₁κ₂⟩ :=
    Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  let _ : Fact κ₂.IsRegular := hκ₂
  refine ⟨κ₂, hκ₂, hκ₀κ₂.isCardinalAccessibleCategory C, fun i ↦ ?_⟩
  let _ : Fact (κ i).IsRegular := hκ i
  let _ : IsCardinalPresentable (X i) (κ i) := hX i
  have hlt := hκκ₁ i
  simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType,
    Cardinal.card_ord] at hlt
  let _ : IsCardinalPresentable (X i) κ₁ := isCardinalPresentable_of_le (X i) hlt.le
  exact isCardinalPresentable_of_le (X i) (hlt.le.trans hκ₁κ₂.le)

end UniformPresentability

namespace MorphismProperty

open SmallObject

variable {C : Type u} [Category.{v} C]

/-- The small-object functorial factorization in a locally presentable category, using the regular
cardinal chosen by Mathlib's `HasSmallObjectArgument`. -/
noncomputable def llp_rlpFactorizationData (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    FunctorialFactorizationData I.rlp.llp I.rlp :=
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : Fact I.smallObjectκ.IsRegular :=
    HasSmallObjectArgument.exists_cardinal.choose_spec.choose
  SmallObject.functorialFactorizationData I I.smallObjectκ

/-- There is a regular cardinal for which the middle-object functor of the small-object
factorization is accessible. -/
lemma exists_isCardinalAccessible_llp_rlpFactorizationData_Z (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (llp_rlpFactorizationData I).Z.IsCardinalAccessible κ := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : Fact I.smallObjectκ.IsRegular :=
    HasSmallObjectArgument.exists_cardinal.choose_spec.choose
  obtain ⟨κ', hκ', hC, hP⟩ := exists_isCardinalAccessibleCategory_and_isCardinalPresentable
    (Sum.elim (fun f : I.toSet ↦ f.val.left) (fun f : I.toSet ↦ f.val.right))
  let _ : Fact κ'.IsRegular := hκ'
  let _ : IsCardinalAccessibleCategory C κ' := hC
  let _ (f : I.toSet) : IsCardinalPresentable f.val.left κ' := hP (Sum.inl f)
  let _ (f : I.toSet) : IsCardinalPresentable f.val.right κ' := hP (Sum.inr f)
  refine ⟨κ', hκ', ?_⟩
  -- The small-object middle-object functor is the iteration followed by `Arrow.leftFunc`.
  change (iteration I I.smallObjectκ ⋙ Arrow.leftFunc).IsCardinalAccessible κ'
  exact isCardinalAccessible_iterationCompLeft I I.smallObjectκ κ'

/-- The middle-object functor of the small-object factorization is accessible. -/
lemma llp_rlpFactorizationData_Z_isAccessible (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    (llp_rlpFactorizationData I).Z.IsAccessible.{w} := by
  obtain ⟨κ, hκ, hZ⟩ := exists_isCardinalAccessible_llp_rlpFactorizationData_Z I
  let _ : Fact κ.IsRegular := hκ
  exact Functor.isAccessible_of_isCardinalAccessible (llp_rlpFactorizationData I).Z κ

/-- A small family of morphisms in a locally presentable category has a functorial factorization
whose middle-object functor is accessible. -/
lemma exists_llp_rlpFactorizationData_isAccessibleZ (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    ∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsAccessible.{w} :=
  ⟨llp_rlpFactorizationData I, llp_rlpFactorizationData_Z_isAccessible I⟩

/-- The set of maps generated by the inclusion of the empty type into a singleton type. -/
@[instance_reducible]
def emptyToUnitMorphismProperty : MorphismProperty (Type w) :=
  ofHoms (X := fun _ : PUnit.{w + 1} ↦ PEmpty.{w + 1})
    (Y := fun _ : PUnit.{w + 1} ↦ PUnit.{w + 1})
    (fun _ : PUnit.{w + 1} ↦ ↾fun (_ : PEmpty.{w + 1}) ↦ (PUnit.unit : PUnit.{w + 1}))

/-- The singleton generator is small by the generic `ofHoms` instance. -/
local instance emptyToUnitMorphismProperty_isSmall :
    emptyToUnitMorphismProperty.{w}.IsSmall.{w} := by
  unfold emptyToUnitMorphismProperty
  infer_instance

/-- Non-vacuity of the named construction on the roadmap's empty-to-singleton generator. -/
example : (llp_rlpFactorizationData.{w} emptyToUnitMorphismProperty.{w}).Z.IsAccessible.{w} :=
  llp_rlpFactorizationData_Z_isAccessible.{w} emptyToUnitMorphismProperty.{w}

end MorphismProperty

end CategoryTheory



#check @CategoryTheory.MorphismProperty.llp_rlpFactorizationData
#check @CategoryTheory.MorphismProperty.llp_rlpFactorizationData_Z_isAccessible
#check @CategoryTheory.MorphismProperty.exists_llp_rlpFactorizationData_isAccessibleZ
#check @CategoryTheory.MorphismProperty.exists_isCardinalAccessible_llp_rlpFactorizationData_Z
#check @CategoryTheory.exists_isCardinalAccessibleCategory_and_isCardinalPresentable
#check @CategoryTheory.SmallObject.isCardinalAccessible_oneStep
#check @CategoryTheory.SmallObject.isCardinalAccessible_iterationFunctor_obj
#check @CategoryTheory.SmallObject.isCardinalAccessible_iteration
#check @CategoryTheory.SmallObject.isCardinalAccessible_iterationCompLeft

#print axioms CategoryTheory.MorphismProperty.llp_rlpFactorizationData
#print axioms CategoryTheory.MorphismProperty.llp_rlpFactorizationData_Z_isAccessible
#print axioms CategoryTheory.MorphismProperty.exists_llp_rlpFactorizationData_isAccessibleZ
#print axioms CategoryTheory.MorphismProperty.exists_isCardinalAccessible_llp_rlpFactorizationData_Z
#print axioms CategoryTheory.exists_isCardinalAccessibleCategory_and_isCardinalPresentable
#print axioms CategoryTheory.SmallObject.isCardinalAccessible_oneStep
#print axioms CategoryTheory.SmallObject.isCardinalAccessible_iterationFunctor_obj
#print axioms CategoryTheory.SmallObject.isCardinalAccessible_iteration
#print axioms CategoryTheory.SmallObject.isCardinalAccessible_iterationCompLeft
