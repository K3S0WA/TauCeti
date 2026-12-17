import TauCeti.CategoryTheory.SmallObject.AccessibleFactorization
import Mathlib.CategoryTheory.Presentable.Finite

universe w v u

namespace CategoryTheory.SmallObject

open Limits Opposite MorphismProperty

variable {C : Type u} [Category.{v} C]

lemma test_shrink [LocallySmall.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C)
    [IsCardinalPresentable X κ] :
    (shrinkCoyoneda.{w}.obj (op X)).IsCardinalAccessible κ := by
  have h₁ : (coyoneda.obj (op X) ⋙ uliftFunctor.{w, v}).IsCardinalAccessible κ :=
    inferInstance
  have h₂ := Functor.isCardinalAccessible_of_natIso
    (shrinkCoyonedaObjCompUliftFunctorIso.{w, v} (op X)).symm κ
  refine ⟨fun J _ _ ↦ ?_⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (shrinkCoyoneda.{w}.obj (op X) ⋙ uliftFunctor.{v, w}) κ J
  exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

lemma test_arrowMk [HasColimitsOfSize.{w, w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] {X Y : C} (f : X ⟶ Y)
    [IsCardinalPresentable X κ] [IsCardinalPresentable Y κ] :
    IsCardinalPresentable (Arrow.mk f) κ := by
  exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) f

lemma test_left [HasColimitsOfSize.{w, w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ := by
  exact inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.fst (𝟭 C) (𝟭 C)) κ)

lemma test_right [HasColimitsOfSize.{w, w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (Arrow.rightFunc : Arrow C ⥤ C).IsCardinalAccessible κ := by
  exact inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.snd (𝟭 C) (𝟭 C)) κ)

end CategoryTheory.SmallObject

namespace CategoryTheory.SmallObject

open Limits Opposite MorphismProperty

universe uι

variable {C : Type u} [Category.{v} C]
variable {ι : Type uι} [Small.{w} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i)
  [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
  (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [∀ i, IsCardinalPresentable (A i) κ] [∀ i, IsCardinalPresentable (B i) κ]

lemma test_cell (X : ι → C) : (cellCoproduct f X).IsCardinalAccessible κ := by
  let _ (i : ι) : IsCardinalPresentable (Arrow.mk (f i)) κ := test_arrowMk κ (f i)
  let _ (i : ι) : (squareRepresentable f i).IsCardinalAccessible κ := test_shrink κ _
  have (k : Discrete ι) :
      ((Discrete.functor (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i))).obj k).IsCardinalAccessible κ := by
    dsimp
    infer_instance
  exact Functor.isCardinalAccessible_colimit (Discrete.functor
    (fun i : ι ↦ squareRepresentable f i ⋙ sigmaConst.{w}.obj (X i))) κ

lemma test_square (X : ι → C) : (squareCoproduct f X).IsCardinalAccessible κ := by
  have := test_cell f κ X
  exact Functor.isCardinalAccessible_of_natIso (cellCoproductIso f X) κ

lemma test_oneStepCompLeft : (functor f ⋙ Arrow.leftFunc).IsCardinalAccessible κ := by
  let F := span (squareCoproductTop f) (squareCoproductLeft f)
  have (k : WalkingSpan) : (F.obj k).IsCardinalAccessible κ := by
    rcases k with (_ | ⟨(_ | _)⟩)
    · dsimp [F]
      exact test_square f κ A
    · dsimp [F]
      let _ := test_left (C := C) κ
      infer_instance
    · dsimp [F]
      exact test_square f κ B
  exact Functor.isCardinalAccessible_of_isColimit
    (F := span (squareCoproductTop f) (squareCoproductLeft f))
    (c := oneStepPushoutCocone f) (isColimitOneStepPushoutCocone f) κ

lemma test_oneStep : (functor f).IsCardinalAccessible κ := by
  have h := test_oneStepCompLeft f κ
  let _ := test_left (C := C) κ
  let _ := test_right (C := C) κ
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (functor f ⋙ Arrow.leftFunc) κ J
  apply PreservesColimit.mk'
  intro _hG
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩
  · exact isColimitOfPreserves (functor f ⋙ Arrow.leftFunc) hc
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

end CategoryTheory.SmallObject

namespace CategoryTheory.SmallObject

open Limits Opposite MorphismProperty

variable {C : Type u} [Category.{v} C]
variable (I : MorphismProperty C) (μ κ : Cardinal.{w}) [Fact μ.IsRegular]
  [OrderBot μ.ord.ToType] [I.IsCardinalForSmallObjectArgument μ]
  [Fact κ.IsRegular] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
  [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
  [∀ f : I.toSet, IsCardinalPresentable f.val.right κ]

lemma test_iterationFunctor_obj (j : μ.ord.ToType) :
    ((iterationFunctor I μ).obj j).IsCardinalAccessible κ := by
  let _ : I.IsSmall.{w} := isSmall I μ
  let _ := hasIterationOfShape I μ
  have hone : (functor I.homFamily).IsCardinalAccessible κ := test_oneStep I.homFamily κ
  let _ : (iterationFunctor I μ).IsWellOrderContinuous :=
    SuccStruct.instIsWellOrderContinuousIterationFunctor (succStruct I μ) μ.ord.ToType
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
      obtain rfl := hj.eq_bot
      let e : (iterationFunctor I μ).obj ⊥ ≅ 𝟭 (Arrow C) :=
        (succStruct I μ).iterationFunctorObjBotIso μ.ord.ToType
      exact Functor.isCardinalAccessible_of_natIso e.symm κ
  | succ j hj ih =>
      let e : (iterationFunctor I μ).obj (Order.succ j) ≅
          (iterationFunctor I μ).obj j ⋙ functor I.homFamily :=
        (succStruct I μ).iterationFunctorObjSuccIso j hj
      exact Functor.isCardinalAccessible_of_natIso e.symm κ
  | isSuccLimit j hj ih =>
      let c := (Set.principalSegIio j).cocone (iterationFunctor I μ)
      have (k : Set.Iio j) :
          (((Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I μ).obj
            k).IsCardinalAccessible κ := ih k.val k.property
      exact Functor.isCardinalAccessible_of_isColimit
        (F := (Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I μ)
        (c := c) ((iterationFunctor I μ).isColimitOfIsWellOrderContinuous j hj) κ

lemma test_iteration : (iteration I μ).IsCardinalAccessible κ := by
  let _ : I.IsSmall.{w} := isSmall I μ
  let _ := hasIterationOfShape I μ
  let c := (succStruct I μ).iterationCocone μ.ord.ToType
  have (j : μ.ord.ToType) :
      (((succStruct I μ).iterationFunctor μ.ord.ToType).obj j).IsCardinalAccessible κ :=
    test_iterationFunctor_obj I μ κ j
  exact Functor.isCardinalAccessible_of_isColimit
    (F := (succStruct I μ).iterationFunctor μ.ord.ToType) (c := c)
    ((succStruct I μ).isColimitIterationCocone μ.ord.ToType) κ

lemma test_iterationCompLeft :
    (iteration I μ ⋙ Arrow.leftFunc).IsCardinalAccessible κ := by
  have := test_iteration I μ κ
  let _ := test_left (C := C) κ
  infer_instance

end CategoryTheory.SmallObject

namespace CategoryTheory.MorphismProperty

open Limits SmallObject

variable {C : Type u} [Category.{v} C]

lemma test_named (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right κ] :
    (llpRlpFactorizationData I).Z.IsCardinalAccessible κ := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : Fact I.smallObjectκ.IsRegular :=
    HasSmallObjectArgument.exists_cardinal.choose_spec.choose
  -- The named data uses its independently chosen iteration cardinal.
  change (iteration I I.smallObjectκ ⋙ Arrow.leftFunc).IsCardinalAccessible κ
  exact test_iterationCompLeft I I.smallObjectκ κ

lemma test_exists (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right κ] :
    ∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsCardinalAccessible κ :=
  ⟨llpRlpFactorizationData I, test_named I κ⟩

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open Limits SmallObject

variable {C : Type u} [Category.{v} C]

lemma test_filtered (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left Cardinal.aleph0.{w}]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right Cardinal.aleph0.{w}] :
    PreservesFilteredColimitsOfSize.{w, w} (llpRlpFactorizationData I).Z := by
  rw [← Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  exact test_named I Cardinal.aleph0.{w}

local instance test_emptyToUnit_isSmall : emptyToUnitMorphismProperty.{w}.IsSmall.{w} := by
  unfold emptyToUnitMorphismProperty
  infer_instance

local instance test_emptyToUnit_left (f : emptyToUnitMorphismProperty.{w}.toSet) :
    IsCardinalPresentable f.val.left Cardinal.aleph0.{w} := by
  rcases f with ⟨⟨X, Y, g⟩, ⟨_i⟩⟩
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
    (hasCardinalLT_of_finite _ _ le_rfl)

local instance test_emptyToUnit_right (f : emptyToUnitMorphismProperty.{w}.toSet) :
    IsCardinalPresentable f.val.right Cardinal.aleph0.{w} := by
  rcases f with ⟨⟨X, Y, g⟩, ⟨_i⟩⟩
  exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
    (hasCardinalLT_of_finite _ _ le_rfl)

example : PreservesFilteredColimitsOfSize.{w, w}
    (llpRlpFactorizationData.{w} emptyToUnitMorphismProperty.{w}).Z :=
  test_filtered emptyToUnitMorphismProperty.{w}

end CategoryTheory.MorphismProperty
