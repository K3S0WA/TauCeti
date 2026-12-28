import TauCeti.CategoryTheory.MorphismProperty.LiftedFactorization

open CategoryTheory TauCeti

namespace CategoryTheory.MorphismProperty.LiftedFactorizationConsumer

universe w v₁ v₂ u₁ u₂

section General

variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (F : FunctorialFactorizationData L R)
  {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
    (FunctorialFactorizationData.ClovL.forget F)}
  (adj : StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget F) ⊣ G)

#check clovLLeftLiftedCounitSourceIso V (F := F) adj
#check clovLLeftLiftedCounitSourceNatIso V (F := F) adj
#check clovLLeftLiftedI V (F := F) adj
#check clovLLeftLiftedP V (F := F) adj
#check clovLLeftLiftedTransport V (F := F) adj
#check clovLLeftLiftedTransport_counit V (F := F) adj

end General

section GeneralDual

variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (F₀ : FunctorialFactorizationData L R)
  {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
    (FunctorialFactorizationData.ClovR.forget F₀)}
  (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget F₀))

#check clovRRightLiftedUnitTargetIso U (F₀ := F₀) adj
#check clovRRightLiftedUnitTargetNatIso U (F₀ := F₀) adj
#check clovRRightLiftedI U (F₀ := F₀) adj
#check clovRRightLiftedP U (F₀ := F₀) adj
#check clovRRightLiftedTransport U (F₀ := F₀) adj
#check clovRRightLiftedTransport_unit U (F₀ := F₀) adj

end GeneralDual

noncomputable abbrev typeWFS := isAccessibleWFS_isomorphisms_top (C := Type 0)

noncomputable abbrev typeF := typeWFS.functorialFactorizationData

noncomputable abbrev leftTypeProjection := StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
  (FunctorialFactorizationData.ClovL.forget typeF)

local instance : leftTypeProjection.IsLeftAdjoint :=
  isLeftAdjoint_clovL_leftLifted_π₁ (𝟭 (Type 0)) typeWFS

noncomputable abbrev leftTypeAdj := Adjunction.ofIsLeftAdjoint leftTypeProjection

noncomputable abbrev rightTypeProjection := StrictCategoricalPullback.π₁ (𝟭 (Type 0)).mapArrow
  (FunctorialFactorizationData.ClovR.forget typeF)

local instance : rightTypeProjection.IsRightAdjoint :=
  isRightAdjoint_clovR_rightLifted_π₁ (𝟭 (Type 0)) typeWFS

noncomputable abbrev rightTypeAdj := Adjunction.ofIsRightAdjoint rightTypeProjection

noncomputable abbrev leftTypeFactorization :=
  clovLLeftLiftedFactorizationChosen (𝟭 (Type 0)) typeWFS

noncomputable abbrev rightTypeFactorization :=
  clovRRightLiftedFactorizationChosen (𝟭 (Type 0)) typeWFS

abbrev boolId : Arrow (Type 0) := CategoryTheory.Arrow.mk (𝟙 Bool)

theorem left_type_zero_bool_fac :
    leftTypeFactorization.i.app boolId ≫ leftTypeFactorization.p.app boolId = boolId.hom :=
  leftTypeFactorization.fac_app

theorem left_type_zero_bool_i_isIso : IsIso (leftTypeFactorization.i.app boolId) :=
  leftTypeFactorization.hi boolId

theorem right_type_zero_bool_fac :
    rightTypeFactorization.i.app boolId ≫ rightTypeFactorization.p.app boolId = boolId.hom :=
  rightTypeFactorization.fac_app

theorem left_type_zero_transport_counit :
    eqToHom (clovLLeftLiftedTransport_obj_eq (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId).symm ≫
      leftTypeProjection.map
        (clovLLeftLiftedTransportIso (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId).inv ≫
      leftTypeAdj.counit.app boolId =
        clovLLeftLiftedCounitHom (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId :=
  clovLLeftLiftedTransport_counit (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId

theorem left_type_zero_counitHom_components :
    (clovLLeftLiftedCounitHom (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId).left = 𝟙 Bool ∧
      (clovLLeftLiftedCounitHom (𝟭 (Type 0)) (F := typeF) leftTypeAdj boolId).right =
        leftTypeFactorization.p.app boolId := by
  constructor
  · simp
  · rfl

theorem right_type_zero_transport_unit :
    rightTypeAdj.unit.app boolId ≫
      rightTypeProjection.map
        (clovRRightLiftedTransportIso (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId).hom ≫
      eqToHom (clovRRightLiftedTransport_obj_eq (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId) =
        clovRRightLiftedUnitHom (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId :=
  clovRRightLiftedTransport_unit (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId

theorem right_type_zero_unitHom_components :
    (clovRRightLiftedUnitHom (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId).left =
        rightTypeFactorization.i.app boolId ∧
      (clovRRightLiftedUnitHom (𝟭 (Type 0)) (F₀ := typeF) rightTypeAdj boolId).right = 𝟙 Bool := by
  constructor
  · rfl
  · simp

end CategoryTheory.MorphismProperty.LiftedFactorizationConsumer
