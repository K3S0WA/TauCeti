/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.EquifierAccessible
public import TauCeti.CategoryTheory.Presentable.Pi
public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Accessible functor categories

A packed presentation of `C ⥤ K` uses one inserter for the action on arrows and one ordinary
equifier of packed transformations for all identity and composition equations. The composition
indices are actual triples
of objects and composable morphisms, so no endpoint transport is needed.

## Main constructions

* `CategoryTheory.FunctorCategoryAccessible.PreFunctor`: object families equipped with an
  unrestricted action on arrows.
* `CategoryTheory.FunctorCategoryAccessible.Model`: the single ordinary equifier
  imposing all functor laws simultaneously.
* `CategoryTheory.FunctorCategoryAccessible.functorModelEquivalence`: the equivalence with the
  functor category, strictly compatible with evaluation.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 6.1, p. 19.
-/

@[expose] public section

namespace CategoryTheory.FunctorCategoryAccessible

open CategoryTheory Limits

universe w vC uC vK uK

variable {C : Type uC} [Category.{vC} C] {K : Type uK} [Category.{vK} K]

/-- The total type of arrows, with endpoints and the morphism in one sigma index. -/
abbrev ArrowIndex (C : Type uC) [Category.{vC} C] := Σ X Y : C, X ⟶ Y

/-- Reindex an object family along a map from total arrows to objects. -/
def arrowReindex (ρ : ArrowIndex C → C) : (∀ _ : C, K) ⥤ (∀ _ : ArrowIndex C, K) :=
  Functor.pi' (fun a => Pi.eval (fun _ : C => K) (ρ a))

/-- The object-family source of an action on arrows. -/
def arrowSource : (∀ _ : C, K) ⥤ (∀ _ : ArrowIndex C, K) :=
  arrowReindex (fun a => a.1)

/-- The object-family target of an action on arrows. -/
def arrowTarget : (∀ _ : C, K) ⥤ (∀ _ : ArrowIndex C, K) :=
  arrowReindex (fun a => a.2.1)

@[simp] lemma arrowSource_obj (F : ∀ _ : C, K) (a : ArrowIndex C) :
    (arrowSource (C := C) (K := K)).obj F a = F a.1 := rfl

@[simp] lemma arrowTarget_obj (F : ∀ _ : C, K) (a : ArrowIndex C) :
    (arrowTarget (C := C) (K := K)).obj F a = F a.2.1 := rfl

/-- Object families with an action on arrows, without identity or composition laws. -/
abbrev PreFunctor (C : Type uC) [Category.{vC} C] (K : Type uK) [Category.{vK} K] :=
  Inserter (arrowSource (C := C) (K := K)) (arrowTarget (C := C) (K := K))

/-- Evaluation of a prefunctor at an object. -/
def preEval (c : C) : PreFunctor C K ⥤ K :=
  Inserter.proj _ _ ⋙ Pi.eval (fun _ : C => K) c

@[simp] lemma preEval_obj (F : PreFunctor C K) (c : C) :
    (preEval (C := C) (K := K) c).obj F = F.obj c := rfl

@[simp] lemma preEval_map {F G : PreFunctor C K} (α : F ⟶ G) (c : C) :
    (preEval (C := C) (K := K) c).map α = α.hom c := rfl

/-- The action of a prefunctor on one morphism. -/
def preMap (F : PreFunctor C K) {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  F.hom ⟨X, Y, f⟩

@[simp] lemma preMap_eq (F : PreFunctor C K) {X Y : C} (f : X ⟶ Y) :
    preMap F f = F.hom ⟨X, Y, f⟩ := rfl

/-- The action on a morphism is natural in the prefunctor. -/
def preMapNat {X Y : C} (f : X ⟶ Y) :
    preEval (C := C) (K := K) X ⟶ preEval (C := C) (K := K) Y where
  app F := preMap F f
  naturality _F _G α := congrFun (Inserter.comm α) ⟨X, Y, f⟩

/-- Indices for all composition equations. -/
abbrev CompositionIndex (C : Type uC) [Category.{vC} C] := Σ X Y Z : C, (X ⟶ Y) × (Y ⟶ Z)

/-- The packed index for composition and identity equations. -/
abbrev LawIndex (C : Type uC) [Category.{vC} C] := CompositionIndex C ⊕ C

/-- The source of the packed composition-or-identity law. -/
def lawSource : LawIndex C → PreFunctor C K ⥤ K :=
  Sum.elim (fun p => preEval (C := C) (K := K) p.1) (fun c => preEval (C := C) (K := K) c)

/-- The target of the packed composition-or-identity law. -/
def lawTarget : LawIndex C → PreFunctor C K ⥤ K :=
  Sum.elim (fun p => preEval (C := C) (K := K) p.2.2.1) (fun c => preEval (C := C) (K := K) c)

/-- The direct or identity side of the packed law. -/
def lawDirect : ∀ i, lawSource (C := C) (K := K) i ⟶ lawTarget (C := C) (K := K) i
  | Sum.inl p => preMapNat (p.2.2.2.1 ≫ p.2.2.2.2)
  | Sum.inr c => preMapNat (𝟙 c)

/-- The composite or identity side of the packed law. -/
def lawComposite : ∀ i, lawSource (C := C) (K := K) i ⟶ lawTarget (C := C) (K := K) i
  | Sum.inl p => preMapNat p.2.2.2.1 ≫ preMapNat p.2.2.2.2
  | Sum.inr _ => 𝟙 _

/-- All law sources, packed into one product-valued functor. -/
def packedLawSource : PreFunctor C K ⥤ (∀ _ : LawIndex C, K) :=
  Functor.pi' (lawSource (C := C) (K := K))

/-- All law targets, packed into one product-valued functor. -/
def packedLawTarget : PreFunctor C K ⥤ (∀ _ : LawIndex C, K) :=
  Functor.pi' (lawTarget (C := C) (K := K))

/-- The direct and identity sides, packed into one natural transformation. -/
def packedLawDirect : packedLawSource (C := C) (K := K) ⟶ packedLawTarget (C := C) (K := K) :=
  NatTrans.pi' (fun i => lawDirect (C := C) (K := K) i)

/-- The composite and identity sides, packed into one natural transformation. -/
def packedLawComposite : packedLawSource (C := C) (K := K) ⟶ packedLawTarget (C := C) (K := K) :=
  NatTrans.pi' (fun i => lawComposite (C := C) (K := K) i)

@[simp] lemma packedLawDirect_app (F : PreFunctor C K) (i : LawIndex C) :
    (packedLawDirect (C := C) (K := K)).app F i = (lawDirect (C := C) (K := K) i).app F := rfl

@[simp] lemma packedLawComposite_app (F : PreFunctor C K) (i : LawIndex C) :
    (packedLawComposite (C := C) (K := K)).app F i = (lawComposite (C := C) (K := K) i).app F := rfl

/-- The property imposing every functor law in one ordinary equifier. -/
def functorProperty : ObjectProperty (PreFunctor C K) :=
  equifier (packedLawDirect (C := C) (K := K)) (packedLawComposite (C := C) (K := K))

/-- The packed model of the functor category. -/
abbrev Model (C : Type uC) [Category.{vC} C] (K : Type uK) [Category.{vK} K] :=
  (functorProperty (C := C) (K := K)).FullSubcategory

/-- The prefunctor determined by a functor. -/
def toPreFunctorObj (F : C ⥤ K) : PreFunctor C K where
  obj := F.obj
  hom a := F.map a.2.2

@[simp] lemma toPreFunctorObj_obj (F : C ⥤ K) (c : C) :
    (toPreFunctorObj F).obj c = F.obj c := rfl

@[simp] lemma toPreFunctorObj_hom (F : C ⥤ K) (a : ArrowIndex C) :
    (toPreFunctorObj F).hom a = F.map a.2.2 := rfl

/-- The prefunctor morphism determined by a natural transformation. -/
def toPreFunctorMap {F G : C ⥤ K} (α : F ⟶ G) :
    toPreFunctorObj F ⟶ toPreFunctorObj G where
  hom := α.app
  comm := by
    funext a
    exact (α.naturality a.2.2).symm

@[simp] lemma toPreFunctorMap_hom {F G : C ⥤ K} (α : F ⟶ G) (c : C) :
    (toPreFunctorMap α).hom c = α.app c := rfl

/-- Every actual functor satisfies the packed law. -/
lemma toPreFunctorObj_mem (F : C ⥤ K) : functorProperty (C := C) (K := K) (toPreFunctorObj F) := by
  -- Expose the packed property and use the ordinary-equifier introduction rule.
  change equifier (packedLawDirect (C := C) (K := K))
    (packedLawComposite (C := C) (K := K)) (toPreFunctorObj F)
  apply mem_equifier
  funext i
  cases i with
  | inl p => exact F.map_comp _ _
  | inr c => exact F.map_id c

/-- The packed model determined by a functor. -/
def toModelObj (F : C ⥤ K) : Model C K where
  obj := toPreFunctorObj F
  property := toPreFunctorObj_mem F

/-- The model morphism determined by a natural transformation. -/
def toModelMap {F G : C ⥤ K} (α : F ⟶ G) : toModelObj F ⟶ toModelObj G :=
  ObjectProperty.homMk (toPreFunctorMap α)

/-- The canonical functor into the packed model. -/
def toModel : (C ⥤ K) ⥤ Model C K where
  obj := toModelObj
  map := toModelMap

@[simp] lemma toModel_obj_obj (F : C ⥤ K) (c : C) :
    (toModel.obj F).obj.obj c = F.obj c := rfl

@[simp] lemma toModel_map_hom {F G : C ⥤ K} (α : F ⟶ G) (c : C) :
    (toModel.map α).hom.hom c = α.app c := rfl

/-- The functor determined by a packed model. -/
def ofModelObj (M : Model C K) : C ⥤ K where
  obj := M.obj.obj
  map := preMap M.obj
  map_id c := by
    have h : equifier (packedLawDirect (C := C) (K := K))
      (packedLawComposite (C := C) (K := K)) M.obj := M.property
    exact congrFun (eq_of_mem_equifier h) (Sum.inr c)
  map_comp f g := by
    have h : equifier (packedLawDirect (C := C) (K := K))
      (packedLawComposite (C := C) (K := K)) M.obj := M.property
    exact congrFun (eq_of_mem_equifier h) (Sum.inl ⟨_, _, _, f, g⟩)

@[simp] lemma ofModelObj_obj (M : Model C K) (c : C) :
    (ofModelObj M).obj c = M.obj.obj c := rfl

@[simp] lemma ofModelObj_map (M : Model C K) {X Y : C} (f : X ⟶ Y) :
    (ofModelObj M).map f = preMap M.obj f := rfl

/-- The natural transformation determined by a model morphism. -/
def ofModelMap {M N : Model C K} (α : M ⟶ N) : ofModelObj M ⟶ ofModelObj N where
  app := α.hom.hom
  naturality X Y f := (congrFun (Inserter.comm α.hom) ⟨X, Y, f⟩).symm

/-- The canonical functor from the packed model to the functor category. -/
def ofModel : Model C K ⥤ (C ⥤ K) where
  obj := ofModelObj
  map := ofModelMap

@[simp] lemma ofModel_map_app {M N : Model C K} (α : M ⟶ N) (c : C) :
    (ofModel.map α).app c = α.hom.hom c := rfl

/-- The round trip from the packed model is isomorphic to the identity. -/
def modelRoundTripIso (M : Model C K) : toModelObj (ofModelObj M) ≅ M :=
  ObjectProperty.isoMk _ (Inserter.mkIso (Iso.refl _) (by
    funext a
    rcases a with ⟨X, Y, f⟩
    -- Sigma indices make the reconstructed action definitionally equal to the original one.
    simp [arrowSource, arrowTarget, arrowReindex, Functor.pi', Pi.eval, toModelObj, ofModelObj,
      toPreFunctorObj, preMap]))

/-- The equivalence between functors and their packed models. -/
def functorModelEquivalence : (C ⥤ K) ≌ Model C K where
  functor := toModel
  inverse := ofModel
  unitIso := NatIso.ofComponents (fun F => Iso.refl F) (fun α => by
    ext c
    change α.app c ≫ 𝟙 _ = 𝟙 _ ≫ α.app c
    simp)
  counitIso := NatIso.ofComponents modelRoundTripIso (fun α => by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    funext c
    change α.hom.hom c ≫ 𝟙 _ = 𝟙 _ ≫ α.hom.hom c
    simp)
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    funext c
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- Evaluation agrees strictly with packed-model evaluation. -/
lemma toModel_comp_preEval (c : C) :
    toModel ⋙ (functorProperty (C := C) (K := K)).ι ⋙ preEval (C := C) (K := K) c =
      (evaluation C K).obj c := rfl

/-- The inverse equivalence also agrees strictly with evaluation. -/
lemma ofModel_comp_evaluation (c : C) : ofModel ⋙ (evaluation C K).obj c =
    (functorProperty (C := C) (K := K)).ι ⋙ preEval (C := C) (K := K) c := rfl


section CardinalBounds

variable (κ : Cardinal.{w})

/-- The total-arrow sigma type has the same cardinal bound as `Arrow C`. -/
lemma hasCardinalLT_arrowIndex (hC : HasCardinalLT (Arrow C) κ) :
    HasCardinalLT (ArrowIndex C) κ :=
  (hasCardinalLT_iff_of_equiv (Arrow.equivSigma C) κ).mp hC

/-- Every hom type is bounded by the total-arrow bound. -/
lemma hasCardinalLT_hom (hC : HasCardinalLT (Arrow C) κ) (X Y : C) :
    HasCardinalLT (X ⟶ Y) κ :=
  hC.of_injective Arrow.mk (Arrow.mk_injective X Y)

/-- The composition-law indices inherit the required cardinal bound. -/
lemma hasCardinalLT_compositionIndex [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ) :
    HasCardinalLT (CompositionIndex C) κ := by
  have hO := hasCardinalLT_of_hasCardinalLT_arrow hC
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  apply hasCardinalLT_sigma _ κ hO
  intro X
  apply hasCardinalLT_sigma _ κ hO
  intro Y
  apply hasCardinalLT_sigma _ κ hO
  intro Z
  exact hasCardinalLT_prod hκ (hasCardinalLT_hom κ hC X Y) (hasCardinalLT_hom κ hC Y Z)

/-- The packed composition-or-identity index has fewer than `κ` elements. -/
lemma hasCardinalLT_lawIndex [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ) :
    HasCardinalLT (LawIndex C) κ := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  rw [hasCardinalLT_sum_iff _ _ _ hκ]
  exact ⟨hasCardinalLT_compositionIndex κ hC, hasCardinalLT_of_hasCardinalLT_arrow hC⟩

end CardinalBounds

/-- Reindexing object families is accessible. -/
lemma arrowReindex_isCardinalAccessible (ρ : ArrowIndex C → C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory K κ] :
    (arrowReindex (K := K) ρ).IsCardinalAccessible κ := by
  let _ : ∀ a, (Pi.eval (fun _ : C => K) (ρ a)).IsCardinalAccessible κ := fun a => by
    refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩⟩
    let _ : HasColimitsOfShape J K := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    exact ⟨Pi.isColimitComponentCocone c hc (ρ a)⟩
  exact Functor.isCardinalAccessible_pi' _ κ

/-- Reindexing preserves presentable objects when both index types are bounded. -/
lemma arrowReindex_preservesCardinalPresentable (ρ : ArrowIndex C → C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    [IsCardinalAccessibleCategory K κ] :
    (arrowReindex (K := K) ρ).PreservesCardinalPresentable κ := by
  have hO := hasCardinalLT_of_hasCardinalLT_arrow hC
  let _ : ∀ a, (Pi.eval (fun _ : C => K) (ρ a)).PreservesCardinalPresentable κ := fun a =>
    { le_inverseImage_isCardinalPresentable X hX :=
        (isCardinalPresentable_pi_iff hO X).mp hX (ρ a) }
  exact Functor.preservesCardinalPresentable_pi' _ κ (hasCardinalLT_arrowIndex κ hC)

/-- Reindexing preserves colimits of ordinal chains. -/
lemma arrowReindex_preservesColimitsOfShape_ord (ρ : ArrowIndex C → C) (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    PreservesColimitsOfShape lam.ord.ToType (arrowReindex (K := K) ρ) := by
  let _ : ∀ a, PreservesColimitsOfShape lam.ord.ToType
      (Pi.eval (fun _ : C => K) (ρ a)) := fun a =>
    ⟨fun {D} => ⟨fun {c} hc => ⟨Pi.isColimitComponentCocone c hc (ρ a)⟩⟩⟩
  exact Functor.preservesColimitsOfShape_pi' _ _

/-- Prefunctor evaluation is accessible. -/
lemma preEval_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ] (c : C) :
    (preEval (C := C) (K := K) c).IsCardinalAccessible κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_of_hasCardinalLT_arrow hC)
  let _ : (arrowSource (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.1) κ
  let _ : (Pi.eval (fun _ : C => K) c).IsCardinalAccessible κ := by
    refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {d} hd => ?_⟩⟩⟩
    let _ : HasColimitsOfShape J K := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    exact ⟨Pi.isColimitComponentCocone d hd c⟩
  change (Inserter.proj (arrowSource (C := C) (K := K)) (arrowTarget (C := C) (K := K)) ⋙
    Pi.eval (fun _ : C => K) c).IsCardinalAccessible κ
  infer_instance

/-- Prefunctor evaluation preserves presentable objects under the exact `(κ, lam)` hypotheses. -/
lemma preEval_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hC : HasCardinalLT (Arrow C) κ)
    [IsCardinalAccessibleCategory K κ] [HasColimitsOfShape lam.ord.ToType K] (c : C) :
    (preEval (C := C) (K := K) c).PreservesCardinalPresentable κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_of_hasCardinalLT_arrow hC)
  let _ : IsCardinalAccessibleCategory (∀ _ : ArrowIndex C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_arrowIndex κ hC)
  let _ : (arrowSource (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.1) κ
  let _ : (arrowTarget (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.2.1) κ
  let _ : (arrowSource (C := C) (K := K)).PreservesCardinalPresentable κ :=
    arrowReindex_preservesCardinalPresentable (K := K) (fun a : ArrowIndex C => a.1) κ hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ArrowIndex C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowSource (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.1) lam
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowTarget (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.2.1) lam
  refine { le_inverseImage_isCardinalPresentable F hF := ?_ }
  change IsCardinalPresentable (F.obj c) κ
  exact (isCardinalPresentable_pi_iff (hasCardinalLT_of_hasCardinalLT_arrow hC) F.obj).mp
    ((Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ F).mp hF) c

/-- Prefunctor evaluation preserves colimits of ordinal chains. -/
lemma preEval_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] (c : C) :
    PreservesColimitsOfShape lam.ord.ToType (preEval (C := C) (K := K) c) := by
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowSource (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.1) lam
  let _ : PreservesColimitsOfShape lam.ord.ToType (Pi.eval (fun _ : C => K) c) :=
    ⟨fun {D} => ⟨fun {d} hd => ⟨Pi.isColimitComponentCocone d hd c⟩⟩⟩
  change PreservesColimitsOfShape lam.ord.ToType
    (Inserter.proj (arrowSource (C := C) (K := K)) (arrowTarget (C := C) (K := K)) ⋙
      Pi.eval (fun _ : C => K) c)
  infer_instance


/-- Chain colimits in the prefunctor inserter are computed on object families. -/
lemma hasColimitsOfShape_preFunctor_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    HasColimitsOfShape lam.ord.ToType (PreFunctor C K) := by
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowSource (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.1) lam
  infer_instance

section PackedAccessibility

variable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
variable (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
variable (hC : HasCardinalLT (Arrow C) κ)
variable [IsCardinalAccessibleCategory K κ] [HasColimitsOfShape lam.ord.ToType K]

include hlam₀ hlamκ hC

/-- The prefunctor inserter is accessible under the exact `(κ, lam)` hypotheses. -/
theorem isCardinalAccessibleCategory_preFunctor :
    IsCardinalAccessibleCategory (PreFunctor C K) κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_of_hasCardinalLT_arrow hC)
  let _ : IsCardinalAccessibleCategory (∀ _ : ArrowIndex C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_arrowIndex κ hC)
  let _ : (arrowSource (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.1) κ
  let _ : (arrowTarget (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.2.1) κ
  let _ : (arrowSource (C := C) (K := K)).PreservesCardinalPresentable κ :=
    arrowReindex_preservesCardinalPresentable (K := K) (fun a : ArrowIndex C => a.1) κ hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ArrowIndex C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowSource (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.1) lam
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowTarget (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.2.1) lam
  exact Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- Presentability in the prefunctor inserter is detected by the object family. -/
theorem isCardinalPresentable_preFunctor_iff (F : PreFunctor C K) :
    IsCardinalPresentable F κ ↔ IsCardinalPresentable F.obj κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_of_hasCardinalLT_arrow hC)
  let _ : IsCardinalAccessibleCategory (∀ _ : ArrowIndex C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_arrowIndex κ hC)
  let _ : (arrowSource (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.1) κ
  let _ : (arrowTarget (C := C) (K := K)).IsCardinalAccessible κ :=
    arrowReindex_isCardinalAccessible (K := K) (fun a : ArrowIndex C => a.2.1) κ
  let _ : (arrowSource (C := C) (K := K)).PreservesCardinalPresentable κ :=
    arrowReindex_preservesCardinalPresentable (K := K) (fun a : ArrowIndex C => a.1) κ hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ArrowIndex C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowSource (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.1) lam
  let _ : PreservesColimitsOfShape lam.ord.ToType (arrowTarget (C := C) (K := K)) :=
    arrowReindex_preservesColimitsOfShape_ord (K := K) (fun a : ArrowIndex C => a.2.1) lam
  exact Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ F

/-- The single packed-equifier model is accessible. -/
theorem isCardinalAccessibleCategory_model : IsCardinalAccessibleCategory (Model C K) κ := by
  let _ := isCardinalAccessibleCategory_preFunctor (K := K) κ lam hlam₀ hlamκ hC
  let _ := hasColimitsOfShape_preFunctor_ord (C := C) (K := K) lam
  let _ : ∀ i, (lawSource (C := C) (K := K) i).IsCardinalAccessible κ := fun i => by
    cases i with
    | inl p => exact preEval_isCardinalAccessible (K := K) κ hC p.1
    | inr c => exact preEval_isCardinalAccessible (K := K) κ hC c
  let _ : ∀ i, (lawTarget (C := C) (K := K) i).IsCardinalAccessible κ := fun i => by
    cases i with
    | inl p => exact preEval_isCardinalAccessible (K := K) κ hC p.2.2.1
    | inr c => exact preEval_isCardinalAccessible (K := K) κ hC c
  let _ : ∀ i, (lawSource (C := C) (K := K) i).PreservesCardinalPresentable κ := fun i => by
    cases i with
    | inl p => exact preEval_preservesCardinalPresentable (K := K) κ lam hlam₀ hlamκ hC p.1
    | inr c => exact preEval_preservesCardinalPresentable (K := K) κ lam hlam₀ hlamκ hC c
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType
      (lawSource (C := C) (K := K) i) := fun i => by
    cases i with
    | inl p => exact preEval_preservesColimitsOfShape_ord (K := K) lam p.1
    | inr c => exact preEval_preservesColimitsOfShape_ord (K := K) lam c
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType
      (lawTarget (C := C) (K := K) i) := fun i => by
    cases i with
    | inl p => exact preEval_preservesColimitsOfShape_ord (K := K) lam p.2.2.1
    | inr c => exact preEval_preservesColimitsOfShape_ord (K := K) lam c
  let _ : IsCardinalAccessibleCategory (∀ _ : LawIndex C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_lawIndex κ hC)
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : LawIndex C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : (packedLawSource (C := C) (K := K)).IsCardinalAccessible κ := by
    change (Functor.pi' (lawSource (C := C) (K := K))).IsCardinalAccessible κ
    exact Functor.isCardinalAccessible_pi' _ κ
  let _ : (packedLawTarget (C := C) (K := K)).IsCardinalAccessible κ := by
    change (Functor.pi' (lawTarget (C := C) (K := K))).IsCardinalAccessible κ
    exact Functor.isCardinalAccessible_pi' _ κ
  let _ : (packedLawSource (C := C) (K := K)).PreservesCardinalPresentable κ := by
    change (Functor.pi' (lawSource (C := C) (K := K))).PreservesCardinalPresentable κ
    exact Functor.preservesCardinalPresentable_pi' _ κ (hasCardinalLT_lawIndex κ hC)
  let _ : PreservesColimitsOfShape lam.ord.ToType (packedLawSource (C := C) (K := K)) := by
    change PreservesColimitsOfShape lam.ord.ToType (Functor.pi' (lawSource (C := C) (K := K)))
    exact Functor.preservesColimitsOfShape_pi' _ _
  let _ : PreservesColimitsOfShape lam.ord.ToType (packedLawTarget (C := C) (K := K)) := by
    change PreservesColimitsOfShape lam.ord.ToType (Functor.pi' (lawTarget (C := C) (K := K)))
    exact Functor.preservesColimitsOfShape_pi' _ _
  exact EquifierAccessible.isCardinalAccessibleCategory_equifier κ lam hlam₀ hlamκ _ _

/-- Presentability in the packed model is detected in the prefunctor inserter. -/
theorem isCardinalPresentable_model_iff (M : Model C K) :
    IsCardinalPresentable M κ ↔ IsCardinalPresentable M.obj κ := by
  let _ := isCardinalAccessibleCategory_preFunctor (K := K) κ lam hlam₀ hlamκ hC
  let _ := hasColimitsOfShape_preFunctor_ord (C := C) (K := K) lam
  let _ : ∀ i, (lawSource (C := C) (K := K) i).IsCardinalAccessible κ := fun i => by
    cases i with
    | inl p => exact preEval_isCardinalAccessible (K := K) κ hC p.1
    | inr c => exact preEval_isCardinalAccessible (K := K) κ hC c
  let _ : ∀ i, (lawTarget (C := C) (K := K) i).IsCardinalAccessible κ := fun i => by
    cases i with
    | inl p => exact preEval_isCardinalAccessible (K := K) κ hC p.2.2.1
    | inr c => exact preEval_isCardinalAccessible (K := K) κ hC c
  let _ : ∀ i, (lawSource (C := C) (K := K) i).PreservesCardinalPresentable κ := fun i => by
    cases i with
    | inl p => exact preEval_preservesCardinalPresentable (K := K) κ lam hlam₀ hlamκ hC p.1
    | inr c => exact preEval_preservesCardinalPresentable (K := K) κ lam hlam₀ hlamκ hC c
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType
      (lawSource (C := C) (K := K) i) := fun i => by
    cases i with
    | inl p => exact preEval_preservesColimitsOfShape_ord (K := K) lam p.1
    | inr c => exact preEval_preservesColimitsOfShape_ord (K := K) lam c
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType
      (lawTarget (C := C) (K := K) i) := fun i => by
    cases i with
    | inl p => exact preEval_preservesColimitsOfShape_ord (K := K) lam p.2.2.1
    | inr c => exact preEval_preservesColimitsOfShape_ord (K := K) lam c
  let _ : IsCardinalAccessibleCategory (∀ _ : LawIndex C, K) κ :=
    isCardinalAccessibleCategory_pi (hasCardinalLT_lawIndex κ hC)
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : LawIndex C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : (packedLawSource (C := C) (K := K)).IsCardinalAccessible κ := by
    change (Functor.pi' (lawSource (C := C) (K := K))).IsCardinalAccessible κ
    exact Functor.isCardinalAccessible_pi' _ κ
  let _ : (packedLawTarget (C := C) (K := K)).IsCardinalAccessible κ := by
    change (Functor.pi' (lawTarget (C := C) (K := K))).IsCardinalAccessible κ
    exact Functor.isCardinalAccessible_pi' _ κ
  let _ : (packedLawSource (C := C) (K := K)).PreservesCardinalPresentable κ := by
    change (Functor.pi' (lawSource (C := C) (K := K))).PreservesCardinalPresentable κ
    exact Functor.preservesCardinalPresentable_pi' _ κ (hasCardinalLT_lawIndex κ hC)
  let _ : PreservesColimitsOfShape lam.ord.ToType (packedLawSource (C := C) (K := K)) := by
    change PreservesColimitsOfShape lam.ord.ToType (Functor.pi' (lawSource (C := C) (K := K)))
    exact Functor.preservesColimitsOfShape_pi' _ _
  let _ : PreservesColimitsOfShape lam.ord.ToType (packedLawTarget (C := C) (K := K)) := by
    change PreservesColimitsOfShape lam.ord.ToType (Functor.pi' (lawTarget (C := C) (K := K)))
    exact Functor.preservesColimitsOfShape_pi' _ _
  exact EquifierAccessible.isCardinalPresentable_equifier_iff κ lam hlam₀ hlamκ _ _ M

/-- AccessibleLimits §4.1.1: a `κ`-small diagram category in `K` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_functorCategory :
    IsCardinalAccessibleCategory (C ⥤ K) κ := by
  let _ := isCardinalAccessibleCategory_model (K := K) κ lam hlam₀ hlamκ hC
  exact (functorModelEquivalence (C := C) (K := K)).symm.isCardinalAccessibleCategory κ

/-- AccessibleLimits §4.1.1: presentability of functors is exactly pointwise presentability. -/
theorem isCardinalPresentable_functorCategory_iff (F : C ⥤ K) :
    IsCardinalPresentable F κ ↔ ∀ c, IsCardinalPresentable (F.obj c) κ := by
  let _ : toModel.IsEquivalence := (functorModelEquivalence (C := C) (K := K)).isEquivalence_functor
  calc
    IsCardinalPresentable F κ ↔ IsCardinalPresentable (toModel.obj F) κ :=
      (isCardinalPresentable_iff_of_isEquivalence F κ toModel).symm
    _ ↔ IsCardinalPresentable (toModel.obj F).obj κ :=
      isCardinalPresentable_model_iff κ lam hlam₀ hlamκ hC _
    _ ↔ IsCardinalPresentable (toModel.obj F).obj.obj κ :=
      isCardinalPresentable_preFunctor_iff κ lam hlam₀ hlamκ hC _
    _ ↔ ∀ c, IsCardinalPresentable (F.obj c) κ :=
      isCardinalPresentable_pi_iff (hasCardinalLT_of_hasCardinalLT_arrow hC) _

end PackedAccessibility

/-- Evaluation is accessible, using only filtered colimits in the target. -/
lemma evaluation_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (c : C) :
    ((evaluation C K).obj c).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  let _ : HasColimitsOfShape J K := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  infer_instance

/-- The pointwise theorem specializes to a discrete diagram with no separate smallness premise. -/
theorem isCardinalPresentable_discreteFunctor_iff {ι : Type uC}
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [HasColimitsOfShape lam.ord.ToType K] (X : ι → K) :
    IsCardinalPresentable (Discrete.functor X) κ ↔ ∀ i, IsCardinalPresentable (X i) κ := by
  have hC : HasCardinalLT (Arrow (Discrete ι)) κ := (hasCardinalLT_arrow_discrete_iff κ).mpr hι
  simpa using (isCardinalPresentable_functorCategory_iff κ lam hlam₀ hlamκ hC (Discrete.functor X))

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- Explicit non-vacuity at `ℵ₀ < ℵ₁`: a singleton-valued discrete diagram in types. -/
theorem discrete_punit_type_nonvacuity :
    IsCardinalAccessibleCategory (Discrete PUnit.{w + 1} ⥤ Type w) (Cardinal.aleph.{w} 1) ∧
      IsCardinalPresentable
        (Discrete.functor (fun _ : PUnit.{w + 1} => PUnit.{w + 1})) (Cardinal.aleph.{w} 1) := by
  have hι : HasCardinalLT PUnit.{w + 1} (Cardinal.aleph.{w} 1) :=
    (TauCeti.hasCardinalLT_aleph_one_iff _).mpr inferInstance
  have hC : HasCardinalLT (Arrow (Discrete PUnit.{w + 1})) (Cardinal.aleph.{w} 1) :=
    (hasCardinalLT_arrow_discrete_iff _).mpr hι
  refine ⟨isCardinalAccessibleCategory_functorCategory _ _ (by simp)
    Cardinal.aleph0_lt_aleph_one hC,
    (isCardinalPresentable_discreteFunctor_iff _ _ (by simp) Cardinal.aleph0_lt_aleph_one hι _).mpr
      (fun _ => (Types.isCardinalPresentable_iff _).mpr hι)⟩

end CategoryTheory.FunctorCategoryAccessible
