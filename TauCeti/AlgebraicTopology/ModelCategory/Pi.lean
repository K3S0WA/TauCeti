/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Accessible
public import TauCeti.CategoryTheory.MorphismProperty.Accessible.Pi

/-!
# Products of model categories

A family of model categories has a model structure on its product with componentwise
fibrations, cofibrations and weak equivalences. The construction below supplies the original
CM1--CM5 fields directly. In the accessible case, explicit pointwise functorial factorizations
also give the two accessible factorizations required by `IsAccessibleModel`.

The three componentwise class structures are instances because they are canonically determined
by the component structures. The model structure itself is named and instance-reducible, rather
than a global instance, so clients choose when to install it.
-/

public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty

universe w v u t

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Fibrations in a product of model categories are the componentwise fibrations. -/
instance piCategoryWithFibrations [∀ i, ModelCategory (C i)] :
    CategoryWithFibrations (∀ i, C i) where
  fibrations := MorphismProperty.pi (fun i => fibrations (C i))

/-- Cofibrations in a product of model categories are the componentwise cofibrations. -/
instance piCategoryWithCofibrations [∀ i, ModelCategory (C i)] :
    CategoryWithCofibrations (∀ i, C i) where
  cofibrations := MorphismProperty.pi (fun i => cofibrations (C i))

/-- Weak equivalences in a product of model categories are componentwise weak equivalences. -/
instance piCategoryWithWeakEquivalences [∀ i, ModelCategory (C i)] :
    CategoryWithWeakEquivalences (∀ i, C i) where
  weakEquivalences := MorphismProperty.pi (fun i => weakEquivalences (C i))

/-- Two-out-of-three holds componentwise in a product category. -/
lemma hasTwoOutOfThreeProperty_pi {W : ∀ i, MorphismProperty (C i)}
    [∀ i, (W i).HasTwoOutOfThreeProperty] :
    (MorphismProperty.pi W).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg i := (W i).comp_mem _ _ (hf i) (hg i)
  of_postcomp _ _ hg hfg i := (W i).of_postcomp _ _ (hg i) (hfg i)
  of_precomp _ _ hf hfg i := (W i).of_precomp _ _ (hf i) (hfg i)

/-- Retract stability holds componentwise in a product category. -/
lemma isStableUnderRetracts_pi {W : ∀ i, MorphismProperty (C i)}
    [∀ i, (W i).IsStableUnderRetracts] :
    (MorphismProperty.pi W).IsStableUnderRetracts where
  of_retract h hg i := MorphismProperty.of_retract (h.map (Pi.eval C i)) (hg i)

/-- Componentwise lifting properties assemble into a lifting property in a product. -/
lemma hasLiftingProperty_pi {A B X Y : ∀ i, C i}
    (i : A ⟶ B) (p : X ⟶ Y) (h : ∀ j, HasLiftingProperty (i j) (p j)) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    let _ := h
    let sq' (j : I) : CommSq (f j) (i j) (p j) (g j) := ⟨congrFun sq.w j⟩
    exact CommSq.HasLift.mk'
      { l := fun j => (sq' j).lift
        fac_left := by funext j; exact (sq' j).fac_left
        fac_right := by funext j; exact (sq' j).fac_right }

/-- Componentwise factorization data give factorizations in a product category. -/
lemma hasFactorization_pi {L R : ∀ i, MorphismProperty (C i)}
    (F : ∀ i, FactorizationData (L i) (R i)) :
    HasFactorization (MorphismProperty.pi L) (MorphismProperty.pi R) where
  nonempty_mapFactorizationData f := ⟨
    { Z := fun i => (F i (f i)).Z
      i := fun i => (F i (f i)).i
      p := fun i => (F i (f i)).p
      fac := by funext i; exact (F i (f i)).fac
      hi := fun i => (F i (f i)).hi
      hp := fun i => (F i (f i)).hp }⟩

section

universe j j'

variable {J : Type j} [Category.{j'} J] {F : J ⥤ ∀ i, C i}

/-- The component of a cone in a product category. -/
@[expose]
def componentCone (c : Cone F) (i : I) : Cone (F ⋙ Pi.eval C i) where
  pt := c.pt i
  π :=
    { app := fun j => c.π.app j i
      naturality := fun _ _ f => congr($(c.π.naturality f) i) }

@[simp]
lemma componentCone_pt (c : Cone F) (i : I) : (componentCone c i).pt = c.pt i := rfl

@[simp]
lemma componentCone_π_app (c : Cone F) (i : I) (j : J) :
    (componentCone c i).π.app j = c.π.app j i := rfl

/-- Assemble componentwise cones into a cone in a product category. -/
@[expose]
def coneOfComponents (c : ∀ i, Cone (F ⋙ Pi.eval C i)) : Cone F where
  pt i := (c i).pt
  π :=
    { app := fun j i => (c i).π.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).π.naturality f }

@[simp]
lemma coneOfComponents_pt (c : ∀ i, Cone (F ⋙ Pi.eval C i)) (i : I) :
    (coneOfComponents c).pt i = (c i).pt := rfl

@[simp]
lemma coneOfComponents_π_app (c : ∀ i, Cone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coneOfComponents c).π.app j i = (c i).π.app j := rfl

/-- A product of componentwise limit cones is a limit cone. -/
def isLimitConeOfComponents {c : ∀ i, Cone (F ⋙ Pi.eval C i)}
    (hc : ∀ i, IsLimit (c i)) : IsLimit (coneOfComponents c) where
  lift s i := (hc i).lift (componentCone s i)
  fac s j := by funext i; exact (hc i).fac (componentCone s i) j
  uniq s m hm := by
    funext i
    exact (hc i).uniq (componentCone s i) (m i) fun j => congr($(hm j) i)

/-- Limits in product categories may be computed componentwise, without identifying the index,
diagram and morphism universes as in the more restrictive Mathlib convenience theorem. -/
theorem hasLimitOfHasLimitCompEval [∀ i, HasLimit (F ⋙ Pi.eval C i)] : HasLimit F :=
  HasLimit.mk
    { cone := coneOfComponents fun _ => limit.cone _
      isLimit := isLimitConeOfComponents fun _ => limit.isLimit _ }

end

/-- Finite limits in a product are computed componentwise. -/
lemma hasFiniteLimits_pi [∀ i, HasFiniteLimits (C i)] :
    HasFiniteLimits (∀ i, C i) where
  out J _ _ := ⟨fun _F =>
    let _ : ∀ i, HasLimitsOfShape J (C i) := fun _ => inferInstance
    hasLimitOfHasLimitCompEval⟩

/-- Finite colimits in a product are computed componentwise. -/
lemma hasFiniteColimits_pi [∀ i, HasFiniteColimits (C i)] :
    HasFiniteColimits (∀ i, C i) where
  out J _ _ := ⟨fun _F =>
    let _ : ∀ i, HasColimitsOfShape J (C i) := fun _ => inferInstance
    Pi.hasColimitOfHasColimitCompEval⟩

/-- Trivial fibrations in the componentwise class structure are componentwise trivial
fibrations. -/
theorem trivialFibrations_pi [∀ i, ModelCategory (C i)] :
    trivialFibrations (∀ i, C i) = MorphismProperty.pi (fun i => trivialFibrations (C i)) := by
  ext X Y f
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- Trivial cofibrations in the componentwise class structure are componentwise trivial
cofibrations. -/
theorem trivialCofibrations_pi [∀ i, ModelCategory (C i)] :
    trivialCofibrations (∀ i, C i) =
      MorphismProperty.pi (fun i => trivialCofibrations (C i)) := by
  ext X Y f
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- The product model structure, constructed directly from the original CM1--CM5 axioms. -/
@[expose, instance_reducible]
def piModelCategory [∀ i, ModelCategory (C i)] : ModelCategory (∀ i, C i) where
  categoryWithFibrations := piCategoryWithFibrations
  categoryWithCofibrations := piCategoryWithCofibrations
  categoryWithWeakEquivalences := piCategoryWithWeakEquivalences
  cm1a := hasFiniteLimits_pi
  cm1b := hasFiniteColimits_pi
  cm2 := hasTwoOutOfThreeProperty_pi
  cm3a := isStableUnderRetracts_pi
  cm3b := isStableUnderRetracts_pi
  cm3c := isStableUnderRetracts_pi
  cm4a i p _ _ _ := by
    apply hasLiftingProperty_pi
    intro j
    have hi : MorphismProperty.pi (fun j => cofibrations (C j)) i := mem_cofibrations i
    have hiw : MorphismProperty.pi (fun j => weakEquivalences (C j)) i :=
      mem_weakEquivalences i
    have hp : MorphismProperty.pi (fun j => fibrations (C j)) p := mem_fibrations p
    let _ : Cofibration (i j) := (cofibration_iff _).2 (hi j)
    let _ : WeakEquivalence (i j) := (weakEquivalence_iff _).2 (hiw j)
    let _ : Fibration (p j) := (fibration_iff _).2 (hp j)
    infer_instance
  cm4b i p _ _ _ := by
    apply hasLiftingProperty_pi
    intro j
    have hi : MorphismProperty.pi (fun j => cofibrations (C j)) i := mem_cofibrations i
    have hp : MorphismProperty.pi (fun j => fibrations (C j)) p := mem_fibrations p
    have hpw : MorphismProperty.pi (fun j => weakEquivalences (C j)) p :=
      mem_weakEquivalences p
    let _ : Cofibration (i j) := (cofibration_iff _).2 (hi j)
    let _ : Fibration (p j) := (fibration_iff _).2 (hp j)
    let _ : WeakEquivalence (p j) := (weakEquivalence_iff _).2 (hpw j)
    infer_instance
  cm5a := by
    rw [trivialCofibrations_pi]
    exact hasFactorization_pi (fun i => factorizationData _ _)
  cm5b := by
    rw [trivialFibrations_pi]
    exact hasFactorization_pi (fun i => factorizationData _ _)

/-- The fibrations of `piModelCategory` are exactly the componentwise fibrations. -/
theorem fibrations_piModelCategory [∀ i, ModelCategory (C i)] :
    @fibrations (∀ i, C i) _ (piModelCategory (C := C)).categoryWithFibrations =
      MorphismProperty.pi (fun i => fibrations (C i)) :=
  rfl

/-- The cofibrations of `piModelCategory` are exactly the componentwise cofibrations. -/
theorem cofibrations_piModelCategory [∀ i, ModelCategory (C i)] :
    @cofibrations (∀ i, C i) _ (piModelCategory (C := C)).categoryWithCofibrations =
      MorphismProperty.pi (fun i => cofibrations (C i)) :=
  rfl

/-- The weak equivalences of `piModelCategory` are exactly the componentwise weak equivalences. -/
theorem weakEquivalences_piModelCategory [∀ i, ModelCategory (C i)] :
    @weakEquivalences (∀ i, C i) _ (piModelCategory (C := C)).categoryWithWeakEquivalences =
      MorphismProperty.pi (fun i => weakEquivalences (C i)) :=
  rfl


/-- The explicit product factorization into componentwise cofibrations and trivial fibrations. -/
@[expose]
noncomputable def piCofibrationFactorizationData [∀ i, ModelCategory (C i)]
    (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    FunctorialFactorizationData
      (MorphismProperty.pi (fun i => cofibrations (C i)))
      (MorphismProperty.pi (fun i => trivialFibrations (C i))) :=
  piFactorizationData fun i =>
    (h i).isAccessibleWFS_cofibrations.functorialFactorizationData

/-- Unfold the cofibration product factorization to the canonical pointwise construction. -/
theorem piCofibrationFactorizationData_eq [∀ i, ModelCategory (C i)]
    (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    piCofibrationFactorizationData h = piFactorizationData (fun i =>
      (h i).isAccessibleWFS_cofibrations.functorialFactorizationData) :=
  rfl

/-- The explicit product factorization into componentwise trivial cofibrations and fibrations. -/
@[expose]
noncomputable def piTrivialCofibrationFactorizationData [∀ i, ModelCategory (C i)]
    (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    FunctorialFactorizationData
      (MorphismProperty.pi (fun i => trivialCofibrations (C i)))
      (MorphismProperty.pi (fun i => fibrations (C i))) :=
  piFactorizationData fun i =>
    (h i).isAccessibleWFS_trivialCofibrations.functorialFactorizationData

/-- Unfold the trivial-cofibration product factorization to the canonical pointwise construction. -/
theorem piTrivialCofibrationFactorizationData_eq [∀ i, ModelCategory (C i)]
    (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    piTrivialCofibrationFactorizationData h = piFactorizationData (fun i =>
      (h i).isAccessibleWFS_trivialCofibrations.functorialFactorizationData) :=
  rfl

/-- The middle functor of the explicit cofibration product factorization is accessible. -/
theorem piCofibrationFactorizationData_Z_isAccessible [Small.{w} I]
    [∀ i, ModelCategory (C i)] (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    (piCofibrationFactorizationData h).Z.IsAccessible.{w} := by
  let _ : ∀ i, IsLocallyPresentable.{w} (C i) := fun i => (h i).isLocallyPresentable
  let _ : ∀ i,
      ((h i).isAccessibleWFS_cofibrations.functorialFactorizationData).Z.IsAccessible.{w} :=
    fun i => (h i).isAccessibleWFS_cofibrations.functorialFactorizationData_Z_isAccessible
  exact piFactorizationData_Z_isAccessible _

/-- The middle functor of the explicit trivial-cofibration product factorization is accessible. -/
theorem piTrivialCofibrationFactorizationData_Z_isAccessible [Small.{w} I]
    [∀ i, ModelCategory (C i)] (h : ∀ i, IsAccessibleModel.{w} (C i)) :
    (piTrivialCofibrationFactorizationData h).Z.IsAccessible.{w} := by
  let _ : ∀ i, IsLocallyPresentable.{w} (C i) := fun i => (h i).isLocallyPresentable
  let _ : ∀ i,
      ((h i).isAccessibleWFS_trivialCofibrations.functorialFactorizationData).Z.IsAccessible.{w} :=
    fun i => (h i).isAccessibleWFS_trivialCofibrations.functorialFactorizationData_Z_isAccessible
  exact piFactorizationData_Z_isAccessible _

/-- A small product of accessible model categories is accessible for the componentwise model
structure. The two factorizations are the named pointwise terms above. -/
theorem isAccessibleModel_pi [Small.{w} I] [∀ i, ModelCategory (C i)]
    [∀ i, IsAccessibleModel.{w} (C i)] :
    @IsAccessibleModel.{w} (∀ i, C i) _ (piModelCategory (C := C)) := by
  let _ : ModelCategory (∀ i, C i) := piModelCategory
  let h : ∀ i, IsAccessibleModel.{w} (C i) := fun i => inferInstance
  have hI : IsAccessibleWFS.{w}
      (MorphismProperty.pi (fun i => cofibrations (C i)))
      (MorphismProperty.pi (fun i => trivialFibrations (C i))) :=
    isAccessibleWFS_pi (fun i => (h i).isAccessibleWFS_cofibrations)
  exact
    { isLocallyPresentable := hI.isLocallyPresentable
      exists_cofibrations := by
        rw [cofibrations_piModelCategory, trivialFibrations_pi]
        exact ⟨piCofibrationFactorizationData h,
          piCofibrationFactorizationData_Z_isAccessible h⟩
      exists_trivialCofibrations := by
        rw [trivialCofibrations_pi, fibrations_piModelCategory]
        exact ⟨piTrivialCofibrationFactorizationData h,
          piTrivialCofibrationFactorizationData_Z_isAccessible h⟩ }

end HomotopicalAlgebra
