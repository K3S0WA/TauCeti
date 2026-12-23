/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.JointAccessibleLimits
public import TauCeti.CategoryTheory.Presentable.JointEquifierAccessible
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Accessible functor categories

For a regular `κ`, an infinite `lam < κ`, a category `C` with fewer than `κ` arrows,
and a `κ`-accessible `K` with colimits of `lam`-chains, the source/target joint inserter
and the identity/composition joint equifier give an explicit model of `C ⥤ K`. The model is
equivalent to the functor category strictly compatibly with evaluation. Consequently `C ⥤ K`
is `κ`-accessible, and a functor is `κ`-presentable exactly when every value is.

The discrete consumer compares this characterization with `isCardinalPresentable_pi_iff`, and
`type_discrete_pUnit_nonvacuity` gives a concrete `(ℵ₁, ℵ₀)` witness. The roadmap's stronger
chain-free accessibility check for `Arrow K` is deliberately not claimed here: this proof retains
the chain hypothesis even in that specialization. The separate counterexample showing why the
smallness bound matters remains in `Presentable.Pi`.

## Main results

* `functorCategoryEquivalence`: the explicit model equivalence and its evaluation compatibility.
* `isCardinalAccessibleCategory_functor`: accessibility of the functor category.
* `isCardinalPresentable_functor_iff`: exact pointwise presentability in both directions.
* `evaluation_preservesCardinalPresentable` and
  `isCardinalPresentable_discreteFunctor_iff`: downstream evaluation/discrete consumers.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 6.1, p. 19.
-/

@[expose] public section

namespace CategoryTheory.FunctorCategoryAccessible

open CategoryTheory Limits

universe w v u v' u'

variable (C : Type u) [Category.{v} C] (K : Type u') [Category.{v'} K]

/-- Source evaluation, indexed by the arrows of `C`. -/
def source : Arrow C → (∀ _ : C, K) ⥤ K :=
  fun f => Pi.eval (fun _ : C => K) f.left

/-- Target evaluation, indexed by the arrows of `C`. -/
def target : Arrow C → (∀ _ : C, K) ⥤ K :=
  fun f => Pi.eval (fun _ : C => K) f.right

@[simp] lemma source_obj (f : Arrow C) (X : ∀ _ : C, K) :
    (source C K f).obj X = X f.left := rfl

@[simp] lemma target_obj (f : Arrow C) (X : ∀ _ : C, K) :
    (target C K f).obj X = X f.right := rfl

@[simp] lemma source_map (f : Arrow C) {X Y : ∀ _ : C, K} (g : X ⟶ Y) :
    (source C K f).map g = g f.left := rfl

@[simp] lemma target_map (f : Arrow C) {X Y : ∀ _ : C, K} (g : X ⟶ Y) :
    (target C K f).map g = g f.right := rfl

/-- Arrow-indexed families of morphisms, before imposing the functor laws. -/
abbrev FamilyModel := jointInserter (source C K) (target C K)

/-- The underlying object-valued family of an arrow-indexed family. -/
abbrev familyProj : FamilyModel C K ⥤ (∀ _ : C, K) :=
  Inserter.proj (Functor.pi' (source C K)) (Functor.pi' (target C K))

/-- Evaluation of an arrow-indexed family at an object. -/
def familyEval (c : C) : FamilyModel C K ⥤ K :=
  familyProj C K ⋙ Pi.eval (fun _ : C => K) c

@[simp] lemma familyEval_obj (c : C) (X : FamilyModel C K) :
    (familyEval C K c).obj X = X.obj c := rfl

/-- A composable pair, packaged without an equality between endpoints. -/
abbrev ComposablePair := Σ (X Y Z : C), (X ⟶ Y) × (Y ⟶ Z)

/-- The index of identity and composition laws. -/
abbrev LawIndex := C ⊕ ComposablePair C

/-- The source object of a functor law. -/
abbrev lawSourceObject : LawIndex C → C
  | Sum.inl c => c
  | Sum.inr p => p.1

/-- The target object of a functor law. -/
abbrev lawTargetObject : LawIndex C → C
  | Sum.inl c => c
  | Sum.inr p => p.2.2.1

/-- The source evaluation of a functor law. -/
def lawSource (i : LawIndex C) : FamilyModel C K ⥤ K :=
  familyEval C K (lawSourceObject (C := C) i)

/-- The target evaluation of a functor law. -/
def lawTarget (i : LawIndex C) : FamilyModel C K ⥤ K :=
  familyEval C K (lawTargetObject (C := C) i)

/-- The morphism assigned to an arrow, as a natural transformation between evaluations. -/
def arrowMap (f : Arrow C) : familyEval C K f.left ⟶ familyEval C K f.right where
  app X := X.hom f
  naturality _ _ g := jointInserterHom_comm g f

@[simp] lemma arrowMap_app (f : Arrow C) (X : FamilyModel C K) :
    (arrowMap C K f).app X = X.hom f := rfl

/-- The arrow-map side of the identity and composition equations. -/
def lawMap : ∀ i, lawSource C K i ⟶ lawTarget C K i
  | Sum.inl c => arrowMap C K (Arrow.mk (𝟙 c))
  | Sum.inr p => arrowMap C K (Arrow.mk (p.2.2.2.1 ≫ p.2.2.2.2))

/-- The identity/composite side of the identity and composition equations. -/
def lawMap' : ∀ i, lawSource C K i ⟶ lawTarget C K i
  | Sum.inl c => 𝟙 (familyEval C K c)
  | Sum.inr p => arrowMap C K (Arrow.mk p.2.2.2.1) ≫ arrowMap C K (Arrow.mk p.2.2.2.2)

/-- The object property imposing all identity and composition laws. -/
def functorProperty : ObjectProperty (FamilyModel C K) :=
  jointEquifier (lawMap C K) (lawMap' C K)

/-- The joint-equifier model of the functor category. -/
abbrev FunctorModel := (functorProperty C K).FullSubcategory

/-- Introduction for the identity and composition laws. -/
lemma mem_functorProperty {A : FamilyModel C K}
    (hid : ∀ c, A.hom (Arrow.mk (𝟙 c)) = 𝟙 (A.obj c))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      A.hom (Arrow.mk (f ≫ g)) = A.hom (Arrow.mk f) ≫ A.hom (Arrow.mk g)) :
    functorProperty C K A := by
  apply mem_jointEquifier
  rintro (c | ⟨X, Y, Z, f, g⟩)
  · exact hid c
  · exact hcomp f g

/-- The identity law held by a model object. -/
lemma map_id (X : FunctorModel C K) (c : C) :
    X.obj.hom (Arrow.mk (𝟙 c)) = 𝟙 (X.obj.obj c) :=
  app_eq_of_mem_jointEquifier X.property (Sum.inl c)

/-- The composition law held by a model object. -/
lemma map_comp (X : FunctorModel C K) {Y Z T : C} (f : Y ⟶ Z) (g : Z ⟶ T) :
    X.obj.hom (Arrow.mk (f ≫ g)) =
      X.obj.hom (Arrow.mk f) ≫ X.obj.hom (Arrow.mk g) :=
  app_eq_of_mem_jointEquifier X.property (Sum.inr ⟨Y, Z, T, f, g⟩)

/-- Interpret a model object as a functor and a model morphism as a natural transformation. -/
def toFunctor : FunctorModel C K ⥤ (C ⥤ K) where
  obj X := {
    obj := X.obj.obj
    map := fun f => X.obj.hom (Arrow.mk f)
    map_id := map_id C K X
    map_comp := map_comp C K X }
  map f := {
    app := fun c => f.hom.hom c
    naturality := fun _ _ g => (jointInserterHom_comm f.hom (Arrow.mk g)).symm }
  map_id _ := by ext c; rfl
  map_comp _ _ := by ext c; rfl

/-- Interpret a functor and its natural transformations as models. -/
def ofFunctor : (C ⥤ K) ⥤ FunctorModel C K where
  obj F := {
    obj := jointInserterMk F.obj (fun f => F.map f.hom)
    property := mem_functorProperty C K F.map_id (fun f g => F.map_comp f g) }
  map f := ObjectProperty.homMk (jointInserterHomMk f.app (fun a => (f.naturality a.hom).symm))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply Inserter.hom_ext
    rfl

@[simp] lemma toFunctor_obj_obj (X : FunctorModel C K) (c : C) :
    ((toFunctor C K).obj X).obj c = X.obj.obj c := rfl

@[simp] lemma toFunctor_obj_map (X : FunctorModel C K) {Y Z : C} (f : Y ⟶ Z) :
    ((toFunctor C K).obj X).map f = X.obj.hom (Arrow.mk f) := rfl

@[simp] lemma ofFunctor_obj_obj (F : C ⥤ K) (c : C) :
    ((ofFunctor C K).obj F).obj.obj c = F.obj c := rfl

/-- The explicit equivalence between the joint-equifier model and the functor category. -/
def functorCategoryEquivalence : FunctorModel C K ≌ (C ⥤ K) where
  functor := toFunctor C K
  inverse := ofFunctor C K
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

/-- Evaluation on the explicit model. -/
def modelEvaluation (c : C) : FunctorModel C K ⥤ K :=
  (functorProperty C K).ι ⋙ familyEval C K c

@[simp] lemma modelEvaluation_obj (c : C) (X : FunctorModel C K) :
    (modelEvaluation C K c).obj X = X.obj.obj c := rfl

/-- The forward equivalence is strictly compatible with evaluation. -/
@[simp] lemma toFunctor_comp_evaluation (c : C) :
    toFunctor C K ⋙ (evaluation C K).obj c = modelEvaluation C K c := rfl

/-- The inverse equivalence is strictly compatible with evaluation. -/
@[simp] lemma ofFunctor_comp_modelEvaluation (c : C) :
    ofFunctor C K ⋙ modelEvaluation C K c = (evaluation C K).obj c := rfl


section Accessibility

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- The composable pairs of a cardinal-small category satisfy the same bound. -/
lemma hasCardinalLT_composablePair (hC : HasCardinalLT (Arrow C) κ)
    (hκ : Cardinal.aleph0 ≤ κ) : HasCardinalLT (ComposablePair C) κ := by
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hC
  have hHom (X Y : C) : HasCardinalLT (X ⟶ Y) κ :=
    hC.of_injective (fun f => Arrow.mk f) (fun f g h => by
      change (Arrow.mk f).hom = (Arrow.mk g).hom
      congr)
  apply hasCardinalLT_sigma _ κ hobj
  intro X
  apply hasCardinalLT_sigma _ κ hobj
  intro Y
  apply hasCardinalLT_sigma _ κ hobj
  intro Z
  exact hasCardinalLT_prod hκ (hHom X Y) (hHom Y Z)

/-- The identity/composition law index of a cardinal-small category satisfies the same bound. -/
lemma hasCardinalLT_lawIndex (hC : HasCardinalLT (Arrow C) κ)
    (hκ : Cardinal.aleph0 ≤ κ) : HasCardinalLT (LawIndex C) κ :=
  (hasCardinalLT_sum_iff _ _ _ hκ).2
    ⟨hasCardinalLT_of_hasCardinalLT_arrow hC, hasCardinalLT_composablePair C hC hκ⟩

/-- The arrow-family model is accessible under the roadmap's `(κ, lam)` hypotheses. -/
theorem isCardinalAccessibleCategory_familyModel (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] : IsCardinalAccessibleCategory (FamilyModel C K) κ := by
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hC
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ := isCardinalAccessibleCategory_pi hobj
  let _ : IsCardinalAccessibleCategory (∀ _ : Arrow C, K) κ := isCardinalAccessibleCategory_pi hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : Arrow C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : ∀ f, (source C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.left
  let _ : ∀ f, (target C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.right
  let _ : ∀ f, (source C K f).PreservesCardinalPresentable κ :=
    fun f => Pi.eval_preservesCardinalPresentable (C := fun _ : C => K) κ hobj f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (source C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (target C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.right
  exact JointInserterAccessible.isCardinalAccessibleCategory_jointInserter
    κ lam hlam₀ hlamκ hC

/-- Presentability in the arrow-family model is exactly pointwise presentability. -/
theorem isCardinalPresentable_familyModel_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] (X : FamilyModel C K) :
    IsCardinalPresentable X κ ↔ ∀ c, IsCardinalPresentable (X.obj c) κ := by
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hC
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ := isCardinalAccessibleCategory_pi hobj
  let _ : IsCardinalAccessibleCategory (∀ _ : Arrow C, K) κ := isCardinalAccessibleCategory_pi hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : Arrow C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : ∀ f, (source C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.left
  let _ : ∀ f, (target C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.right
  let _ : ∀ f, (source C K f).PreservesCardinalPresentable κ :=
    fun f => Pi.eval_preservesCardinalPresentable (C := fun _ : C => K) κ hobj f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (source C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (target C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.right
  exact (JointInserterAccessible.isCardinalPresentable_jointInserter_iff
    κ lam hlam₀ hlamκ hC X).trans (isCardinalPresentable_pi_iff hobj X.obj)

/-- Object evaluation on the arrow-family model is accessible. -/
lemma familyEval_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hC : HasCardinalLT C κ) [IsCardinalAccessibleCategory K κ] (c : C) :
    (familyEval C K c).IsCardinalAccessible κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ := isCardinalAccessibleCategory_pi hC
  let _ : ∀ f, (source C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.left
  let _ : (familyProj C K).IsCardinalAccessible κ :=
    JointInserterAccessible.proj_isCardinalAccessible κ (source C K) (target C K)
  let _ : (Pi.eval (fun _ : C => K) c).IsCardinalAccessible κ :=
    Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ c
  -- Expose the defining composite so that the composition instance applies.
  change (familyProj C K ⋙ Pi.eval (fun _ : C => K) c).IsCardinalAccessible κ
  infer_instance

/-- Object evaluation on the arrow-family model preserves chain colimits. -/
lemma familyEval_preservesColimitsOfShape_ord (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] (c : C) :
    PreservesColimitsOfShape lam.ord.ToType (familyEval C K c) := by
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (source C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.left
  let _ : PreservesColimitsOfShape lam.ord.ToType (familyProj C K) :=
    JointInserterAccessible.proj_preservesColimitsOfShape_ord lam (source C K) (target C K)
  let _ : PreservesColimitsOfShape lam.ord.ToType (Pi.eval (fun _ : C => K) c) :=
    Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType c
  -- Expose the defining composite so that the composition instance applies.
  change PreservesColimitsOfShape lam.ord.ToType
    (familyProj C K ⋙ Pi.eval (fun _ : C => K) c)
  infer_instance

/-- Object evaluation on the accessible arrow-family model preserves presentable objects. -/
lemma familyEval_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] (c : C) :
    (familyEval C K c).PreservesCardinalPresentable κ := by
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hC
  let _ : IsCardinalAccessibleCategory (∀ _ : C, K) κ := isCardinalAccessibleCategory_pi hobj
  let _ : IsCardinalAccessibleCategory (∀ _ : Arrow C, K) κ := isCardinalAccessibleCategory_pi hC
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : Arrow C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : ∀ f, (source C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.left
  let _ : ∀ f, (target C K f).IsCardinalAccessible κ :=
    fun f => Pi.eval_isCardinalAccessible (C := fun _ : C => K) κ f.right
  let _ : ∀ f, (source C K f).PreservesCardinalPresentable κ :=
    fun f => Pi.eval_preservesCardinalPresentable (C := fun _ : C => K) κ hobj f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (source C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.left
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (target C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.right
  let _ : (familyProj C K).PreservesCardinalPresentable κ :=
    JointInserterAccessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ hC
  let _ : (Pi.eval (fun _ : C => K) c).PreservesCardinalPresentable κ :=
    Pi.eval_preservesCardinalPresentable (C := fun _ : C => K) κ hobj c
  -- Expose the defining composite so that the composition instance applies.
  change (familyProj C K ⋙ Pi.eval (fun _ : C => K) c).PreservesCardinalPresentable κ
  infer_instance

end Accessibility



/-- Chain colimits in the arrow-family model are computed on underlying families. -/
lemma hasColimitsOfShape_familyModel (lam : Cardinal.{w})
    [HasColimitsOfShape lam.ord.ToType K] :
    HasColimitsOfShape lam.ord.ToType (FamilyModel C K) := by
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : C, K) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ : ∀ f, PreservesColimitsOfShape lam.ord.ToType (source C K f) :=
    fun f => Pi.eval_preservesColimitsOfShape (C := fun _ : C => K) lam.ord.ToType f.left
  let _ : PreservesColimitsOfShape lam.ord.ToType (Functor.pi' (source C K)) :=
    Functor.preservesColimitsOfShape_pi' (source C K) lam.ord.ToType
  infer_instance

/-- Accessibility and exact pointwise presentability of the joint-equifier model. -/
theorem functorModel_accessible_and_presentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] :
    IsCardinalAccessibleCategory (FunctorModel C K) κ ∧
      ∀ X : FunctorModel C K,
        IsCardinalPresentable X κ ↔ ∀ c, IsCardinalPresentable (X.obj.obj c) κ := by
  have hκ := hlam₀.trans hlamκ.le
  have hobj := hasCardinalLT_of_hasCardinalLT_arrow hC
  let _ := isCardinalAccessibleCategory_familyModel C K κ lam hlam₀ hlamκ hC
  let _ := hasColimitsOfShape_familyModel C K lam
  let _ : ∀ i, (lawSource C K i).IsCardinalAccessible κ :=
    fun i => familyEval_isCardinalAccessible C K κ hobj (lawSourceObject (C := C) i)
  let _ : ∀ i, (lawTarget C K i).IsCardinalAccessible κ :=
    fun i => familyEval_isCardinalAccessible C K κ hobj (lawTargetObject (C := C) i)
  let _ : ∀ i, (lawSource C K i).PreservesCardinalPresentable κ :=
    fun i => familyEval_preservesCardinalPresentable
      C K κ lam hlam₀ hlamκ hC (lawSourceObject (C := C) i)
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType (lawSource C K i) :=
    fun i => familyEval_preservesColimitsOfShape_ord C K lam (lawSourceObject (C := C) i)
  let _ : ∀ i, PreservesColimitsOfShape lam.ord.ToType (lawTarget C K i) :=
    fun i => familyEval_preservesColimitsOfShape_ord C K lam (lawTargetObject (C := C) i)
  have hL := hasCardinalLT_lawIndex C hC hκ
  refine ⟨JointEquifierAccessible.isCardinalAccessibleCategory_jointEquifier
    κ lam hlam₀ hlamκ hL (lawMap C K) (lawMap' C K), fun X => ?_⟩
  exact (JointEquifierAccessible.isCardinalPresentable_jointEquifier_iff
    κ lam hlam₀ hlamκ hL (lawMap C K) (lawMap' C K) X).trans
      (isCardinalPresentable_familyModel_iff C K κ lam hlam₀ hlamκ hC X.obj)

/-- The joint-equifier model is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_functorModel (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] :
    IsCardinalAccessibleCategory (FunctorModel C K) κ :=
  (functorModel_accessible_and_presentable C K κ lam hlam₀ hlamκ hC).1

/-- Presentability in the joint-equifier model is exactly pointwise presentability. -/
theorem isCardinalPresentable_functorModel_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] (X : FunctorModel C K) :
    IsCardinalPresentable X κ ↔ ∀ c, IsCardinalPresentable (X.obj.obj c) κ :=
  (functorModel_accessible_and_presentable C K κ lam hlam₀ hlamκ hC).2 X

/-- **AccessibleLimits §4.1.1**: a cardinal-small diagram category in an accessible category
with the required chain colimits is accessible. -/
theorem isCardinalAccessibleCategory_functor (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] : IsCardinalAccessibleCategory (C ⥤ K) κ := by
  let _ := isCardinalAccessibleCategory_functorModel C K κ lam hlam₀ hlamκ hC
  exact (functorCategoryEquivalence C K).isCardinalAccessibleCategory κ

/-- **AccessibleLimits §4.1.1**: a functor is presentable exactly when all its values are. -/
theorem isCardinalPresentable_functor_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] (F : C ⥤ K) :
    IsCardinalPresentable F κ ↔ ∀ c, IsCardinalPresentable (F.obj c) κ := by
  let _ : (toFunctor C K).IsEquivalence := (functorCategoryEquivalence C K).isEquivalence_functor
  exact (isCardinalPresentable_iff_of_isEquivalence
    ((ofFunctor C K).obj F) κ (toFunctor C K)).trans
      (isCardinalPresentable_functorModel_iff C K κ lam hlam₀ hlamκ hC ((ofFunctor C K).obj F))



/-- Evaluation preserves filtered colimits, hence is accessible, without a smallness hypothesis. -/
lemma evaluation_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (c : C) :
    ((evaluation C K).obj c).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  let _ : HasColimitsOfShape J K := HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  infer_instance

/-- Under the roadmap hypotheses, evaluation preserves presentable objects by the forward
pointwise-presentability direction. -/
lemma evaluation_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (hC : HasCardinalLT (Arrow C) κ) [IsCardinalAccessibleCategory K κ]
    [HasColimitsOfShape lam.ord.ToType K] (c : C) :
    ((evaluation C K).obj c).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable F hF :=
    (isCardinalPresentable_functor_iff C K κ lam hlam₀ hlamκ hC F).1 hF c

/-- On a discrete diagram, the new characterization agrees with the accepted product
characterization under `piEquivalenceFunctorDiscrete`. -/
theorem isCardinalPresentable_discreteFunctor_iff {I : Type u}
    (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hI : HasCardinalLT I κ)
    [IsCardinalAccessibleCategory K κ] [HasColimitsOfShape lam.ord.ToType K] (X : I → K) :
    IsCardinalPresentable ((piEquivalenceFunctorDiscrete I K).functor.obj X) κ ↔
      IsCardinalPresentable X κ := by
  have hC : HasCardinalLT (Arrow (Discrete I)) κ := (hasCardinalLT_arrow_discrete_iff κ).2 hI
  rw [isCardinalPresentable_functor_iff (Discrete I) K κ lam hlam₀ hlamκ hC]
  constructor
  · intro h
    exact (isCardinalPresentable_pi_iff hI X).2 (fun i => h ⟨i⟩)
  · intro h j
    obtain ⟨i⟩ := j
    exact (isCardinalPresentable_pi_iff hI X).1 h i

section Nonvacuity

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- The hypotheses and both conclusions are inhabited by the point-valued discrete diagram in
`Type` at `(ℵ₁, ℵ₀)`. -/
theorem type_discrete_pUnit_nonvacuity :
    IsCardinalAccessibleCategory (Discrete PUnit.{1} ⥤ Type) (Cardinal.aleph.{0} 1) ∧
      IsCardinalPresentable (Discrete.functor (fun _ : PUnit.{1} => PUnit.{1}))
        (Cardinal.aleph.{0} 1) := by
  have hI : HasCardinalLT PUnit.{1} (Cardinal.aleph.{0} 1) :=
    (TauCeti.hasCardinalLT_aleph_one_iff PUnit.{1}).2 inferInstance
  have hC : HasCardinalLT (Arrow (Discrete PUnit.{1})) (Cardinal.aleph.{0} 1) :=
    (hasCardinalLT_arrow_discrete_iff _).2 hI
  have h₀ : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := Cardinal.aleph0_lt_aleph_one
  refine ⟨isCardinalAccessibleCategory_functor (Discrete PUnit.{1}) Type _ _ h₀ hκ hC, ?_⟩
  rw [isCardinalPresentable_functor_iff (Discrete PUnit.{1}) Type _ _ h₀ hκ hC]
  rintro ⟨i⟩
  exact (Types.isCardinalPresentable_iff _).2 hI

end Nonvacuity


end CategoryTheory.FunctorCategoryAccessible
