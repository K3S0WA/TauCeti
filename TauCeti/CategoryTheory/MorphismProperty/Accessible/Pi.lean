/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Pi
public import TauCeti.CategoryTheory.MorphismProperty.Accessible
public import TauCeti.CategoryTheory.Presentable.Pi

/-!
# Accessible weak factorization systems in products of categories

Pointwise functorial factorizations assemble into a functorial factorization in a product of
categories. For a `w`-small family, accessibility of the component systems implies accessibility
of the product system.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

universe w v u t

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {L R : ∀ i, MorphismProperty (C i)}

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

-- The ordinary arrow constructor is qualified below because `MorphismProperty.Arrow.mk` is
-- also in scope in this namespace.

/-- The pointwise product of functorial factorization data. -/
@[expose]
def piFactorizationData (F : ∀ i, FunctorialFactorizationData (L i) (R i)) :
    FunctorialFactorizationData (MorphismProperty.pi L) (MorphismProperty.pi R) where
  Z := Arrow.pi ⋙ Functor.pi (fun i => (F i).Z)
  i :=
    { app := fun f i => (F i).i.app ((Arrow.pi (C := C)).obj f i)
      naturality := fun _ _ φ => by
        funext i
        exact (F i).i.naturality (((Arrow.pi (C := C)).map φ) i) }
  p :=
    { app := fun f i => (F i).p.app ((Arrow.pi (C := C)).obj f i)
      naturality := fun _ _ φ => by
        funext i
        exact (F i).p.naturality (((Arrow.pi (C := C)).map φ) i) }
  fac := by
    ext f i
    exact (F i).fac_app
  hi f i := (F i).hi _
  hp f i := (F i).hp _

@[simp]
lemma piFactorizationData_Z (F : ∀ i, FunctorialFactorizationData (L i) (R i)) :
    (piFactorizationData F).Z = Arrow.pi ⋙ Functor.pi (fun i => (F i).Z) :=
  rfl

lemma piFactorizationData_Z_obj (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    (f : Arrow (∀ i, C i)) (i : I) :
    ((piFactorizationData F).Z.obj f) i = (F i).Z.obj (CategoryTheory.Arrow.mk (f.hom i)) :=
  rfl

@[simp]
lemma piFactorizationData_Z_map (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    {f g : Arrow (∀ i, C i)} (φ : f ⟶ g) (i : I) :
    ((piFactorizationData F).Z.map φ) i =
      (F i).Z.map (((Arrow.pi (C := C)).map φ) i) :=
  rfl

@[simp]
lemma piFactorizationData_i_app (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    (f : Arrow (∀ i, C i)) (i : I) :
    ((piFactorizationData F).i.app f) i = (F i).i.app (CategoryTheory.Arrow.mk (f.hom i)) :=
  rfl

@[simp]
lemma piFactorizationData_p_app (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    (f : Arrow (∀ i, C i)) (i : I) :
    ((piFactorizationData F).p.app f) i = (F i).p.app (CategoryTheory.Arrow.mk (f.hom i)) :=
  rfl

@[simp]
lemma piFactorizationData_factorizationData_Z
    (F : ∀ i, FunctorialFactorizationData (L i) (R i)) {X Y : ∀ i, C i}
    (f : X ⟶ Y) (i : I) :
    ((piFactorizationData F).factorizationData f).Z i =
      ((F i).factorizationData (f i)).Z :=
  rfl

@[simp]
lemma piFactorizationData_factorizationData_i
    (F : ∀ i, FunctorialFactorizationData (L i) (R i)) {X Y : ∀ i, C i}
    (f : X ⟶ Y) (i : I) :
    ((piFactorizationData F).factorizationData f).i i =
      ((F i).factorizationData (f i)).i :=
  rfl

@[simp]
lemma piFactorizationData_factorizationData_p
    (F : ∀ i, FunctorialFactorizationData (L i) (R i)) {X Y : ∀ i, C i}
    (f : X ⟶ Y) (i : I) :
    ((piFactorizationData F).factorizationData f).p i =
      ((F i).factorizationData (f i)).p :=
  rfl

/-- Pointwise weak factorization systems with pointwise functorial factorizations form a weak
factorization system on the product category. -/
lemma isWeakFactorizationSystem_pi_of_piFactorizationData
    (hWFS : ∀ i, IsWeakFactorizationSystem (L i) (R i))
    (F : ∀ i, FunctorialFactorizationData (L i) (R i)) :
    IsWeakFactorizationSystem (MorphismProperty.pi L) (MorphismProperty.pi R) := by
  let _ : ∀ i, IsWeakFactorizationSystem (L i) (R i) := hWFS
  let _ : ∀ i, (L i).IsStableUnderRetracts := fun i => by
    rw [← llp_eq_of_wfs (L i) (R i)]
    infer_instance
  let _ : ∀ i, (R i).IsStableUnderRetracts := fun i => by
    rw [← rlp_eq_of_wfs (L i) (R i)]
    infer_instance
  let _ : (MorphismProperty.pi L).IsStableUnderRetracts :=
    { of_retract := fun h hg i => MorphismProperty.of_retract (h.map (Pi.eval C i)) (hg i) }
  let _ : (MorphismProperty.pi R).IsStableUnderRetracts :=
    { of_retract := fun h hg i => MorphismProperty.of_retract (h.map (Pi.eval C i)) (hg i) }
  let _ : HasFactorization (MorphismProperty.pi L) (MorphismProperty.pi R) :=
    { nonempty_mapFactorizationData := fun f =>
        ⟨(piFactorizationData F).factorizationData f⟩ }
  apply IsWeakFactorizationSystem.mk'
  intro A B X Y i p hi hp
  let _ : ∀ j, HasLiftingProperty (i j) (p j) := fun j =>
    hasLiftingProperty_of_wfs (i j) (p j) (hi j) (hp j)
  refine ⟨fun {f g} sq => ?_⟩
  let sq' (j : I) : CommSq (f j) (i j) (p j) (g j) := ⟨congrFun sq.w j⟩
  exact CommSq.HasLift.mk'
    { l := fun j => (sq' j).lift
      fac_left := by
        funext j
        exact (sq' j).fac_left
      fac_right := by
        funext j
        exact (sq' j).fac_right }

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open CategoryTheory Limits

universe w v u t

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {L R : ∀ i, MorphismProperty (C i)}

/-- A small family of accessible middle functors admits one regular cardinal that also bounds the
index and makes every component category accessible. -/
lemma exists_cardinal_piFactorizationData [Small.{w} I]
    [∀ i, IsLocallyPresentable.{w} (C i)]
    (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    [∀ i, (F i).Z.IsAccessible.{w}] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), HasCardinalLT I κ ∧
      (∀ i, IsCardinalAccessibleCategory (C i) κ) ∧ ∀ i, (F i).Z.IsCardinalAccessible κ := by
  choose κC hκC hC using fun i => IsLocallyPresentable.exists_cardinal.{w} (C i)
  let _ : ∀ i, Fact (κC i).IsRegular := hκC
  let _ : ∀ i, IsCardinalLocallyPresentable (C i) (κC i) := hC
  let _ : ∀ i, IsCardinalAccessibleCategory (C i) (κC i) := fun i => inferInstance
  obtain ⟨κ₁, hκ₁, hκCκ₁⟩ := Cardinal.SharplyLT.exists_of_small κC
  let _ : Fact κ₁.IsRegular := hκ₁
  choose κF hκF hF using fun i => Functor.IsAccessible.exists_cardinal (F i).Z
  let _ : ∀ i, Fact (κF i).IsRegular := hκF
  let _ : ∀ i, (F i).Z.IsCardinalAccessible (κF i) := hF
  obtain ⟨κ₂, hκ₂, hκFκ₂⟩ := Cardinal.SharplyLT.exists_of_small κF
  let _ : Fact κ₂.IsRegular := hκ₂
  obtain ⟨κI, hκI, hI⟩ := HasCardinalLT.exists_regular_cardinal.{w} I
  let _ : Fact κI.IsRegular := ⟨hκI⟩
  obtain ⟨κ, hκ, h₁, h₂, h₃⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κ₂ κI
  let _ : Fact κ.IsRegular := hκ
  refine ⟨κ, hκ, hI.of_le h₃.le, fun i => ?_, fun i => ?_⟩
  · exact ((hκCκ₁ i).trans h₁).isCardinalAccessibleCategory (C i)
  · exact Functor.isCardinalAccessible_of_le (F i).Z ((hκFκ₂ i).trans h₂).le

/-- At a common regular cardinal, the actual middle functor of pointwise factorization data is
accessible. -/
lemma piFactorizationData_Z_isCardinalAccessible
    (F : ∀ i, FunctorialFactorizationData (L i) (R i)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, HasCardinalFilteredColimits (Arrow (C i)) κ]
    [∀ i, (F i).Z.IsCardinalAccessible κ] :
    (piFactorizationData F).Z.IsCardinalAccessible κ := by
  let _ : (Functor.pi (fun i => (F i).Z)).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_pi (fun i => (F i).Z) κ
  rw [piFactorizationData_Z]
  infer_instance

/-- The actual middle functor of pointwise factorization data is accessible when every component
category is locally presentable and every component middle functor is accessible. -/
lemma piFactorizationData_Z_isAccessible [Small.{w} I]
    [∀ i, IsLocallyPresentable.{w} (C i)]
    (F : ∀ i, FunctorialFactorizationData (L i) (R i))
    [∀ i, (F i).Z.IsAccessible.{w}] :
    (piFactorizationData F).Z.IsAccessible.{w} := by
  obtain ⟨κ, hκ, _, _, hF⟩ := exists_cardinal_piFactorizationData F
  let _ : Fact κ.IsRegular := hκ
  let _ : ∀ i, (F i).Z.IsCardinalAccessible κ := hF
  let _ : (piFactorizationData F).Z.IsCardinalAccessible κ :=
    piFactorizationData_Z_isCardinalAccessible F κ
  exact Functor.isAccessible_of_isCardinalAccessible (piFactorizationData F).Z κ

/-- Accessible weak factorization systems are stable under small products of categories. -/
lemma isAccessibleWFS_pi [Small.{w} I] (h : ∀ i, IsAccessibleWFS.{w} (L i) (R i)) :
    IsAccessibleWFS.{w} (MorphismProperty.pi L) (MorphismProperty.pi R) := by
  let F : ∀ i, FunctorialFactorizationData (L i) (R i) :=
    fun i => (h i).functorialFactorizationData
  let _ : ∀ i, IsLocallyPresentable.{w} (C i) := fun i => (h i).isLocallyPresentable
  let _ : ∀ i, (F i).Z.IsAccessible.{w} := fun i =>
    (h i).functorialFactorizationData_Z_isAccessible
  obtain ⟨κ, hκ, hI, hC, hF⟩ := exists_cardinal_piFactorizationData F
  let _ : Fact κ.IsRegular := hκ
  let _ : ∀ i, IsCardinalAccessibleCategory (C i) κ := hC
  have hacc : IsCardinalAccessibleCategory (∀ i, C i) κ :=
    isCardinalAccessibleCategory_pi hI
  let _ : HasColimitsOfSize.{w, w} (∀ i, C i) := ⟨fun J _ =>
    ⟨fun G =>
      let _ : ∀ i, HasColimitsOfShape J (C i) := fun i => inferInstance
      Pi.hasColimitOfHasColimitCompEval⟩⟩
  have hC' : IsLocallyPresentable.{w} (∀ i, C i) := ⟨κ, hκ,
    { toHasCardinalFilteredGenerator := hacc.toHasCardinalFilteredGenerator
      toHasColimitsOfSize := inferInstance }⟩
  let _ : ∀ i, (F i).Z.IsCardinalAccessible κ := hF
  let _ : (piFactorizationData F).Z.IsCardinalAccessible κ :=
    piFactorizationData_Z_isCardinalAccessible F κ
  have hZ : (piFactorizationData F).Z.IsAccessible.{w} :=
    Functor.isAccessible_of_isCardinalAccessible (piFactorizationData F).Z κ
  exact IsAccessibleWFS.of hC'
    (isWeakFactorizationSystem_pi_of_piFactorizationData
      (fun i => (h i).isWeakFactorizationSystem) F)
    (piFactorizationData F) hZ

/-- Isomorphisms in a product category are precisely the componentwise isomorphisms. -/
lemma pi_isomorphisms :
    MorphismProperty.pi (fun i => isomorphisms (C i)) = isomorphisms (∀ i, C i) := by
  ext X Y f
  exact (isIso_pi_iff f).symm

/-- The pointwise top morphism class in a product category is the top class. -/
lemma pi_top : MorphismProperty.pi (fun i : I => (⊤ : MorphismProperty (C i))) = ⊤ := by
  ext X Y f
  simp [MorphismProperty.pi]

namespace AccessibleWFSProductChecks

/-- The identity-left factorization in each of two copies of `Type w` gives the pointwise product
factorization. -/
@[expose]
def typeTwoIsomorphismsTopFactorizationData :
    FunctorialFactorizationData
      (MorphismProperty.pi (fun _ : Fin 2 => isomorphisms (Type w)))
      (MorphismProperty.pi (fun _ : Fin 2 => ⊤)) :=
  piFactorizationData (fun _ => isomorphismsTopFactorizationData)

/-- The `(isomorphisms, ⊤)` accessible weak factorization system on two copies of `Type w`.
This is a nonempty product and all four displayed premises are discharged by the component
construction, not by an empty-family argument. -/
theorem isAccessibleWFS_typeTwo_isomorphisms_top :
    IsAccessibleWFS.{w} (isomorphisms (∀ _ : Fin 2, Type w)) ⊤ := by
  rw [← pi_isomorphisms, ← pi_top]
  exact isAccessibleWFS_pi (fun _ => isAccessibleWFS_isomorphisms_top)

/-- Two copies of the explicit nonidentity map from `Bool` to `PUnit`. -/
@[expose]
def boolUnitArrowTwo : Arrow (∀ _ : Fin 2, Type 0) :=
  CategoryTheory.Arrow.mk (fun _ : Fin 2 => AccessibleWFSChecks.boolUnitArrow.hom)

/-- The pointwise factorization of the explicit map in two copies of `Type 0`. -/
@[expose]
def boolUnitTwoFactorization :=
  typeTwoIsomorphismsTopFactorizationData.{0}.factorizationData boolUnitArrowTwo.hom

@[simp]
lemma boolUnitArrowTwo_hom (i : Fin 2) :
    boolUnitArrowTwo.hom i = AccessibleWFSChecks.boolUnitArrow.hom :=
  rfl

@[simp]
lemma boolUnitTwoFactorization_middle (i : Fin 2) :
    boolUnitTwoFactorization.Z i = Bool :=
  rfl

@[simp]
lemma boolUnitTwoFactorization_i (i : Fin 2) :
    boolUnitTwoFactorization.i i = 𝟙 Bool :=
  rfl

@[simp]
lemma boolUnitTwoFactorization_p (i : Fin 2) :
    boolUnitTwoFactorization.p i = AccessibleWFSChecks.boolUnitArrow.hom :=
  rfl

/-- The explicit first factor is a componentwise isomorphism. -/
lemma boolUnitTwoFactorization_hi :
    (MorphismProperty.pi (fun _ : Fin 2 => isomorphisms (Type 0)))
      boolUnitTwoFactorization.i :=
  boolUnitTwoFactorization.hi

/-- The explicit second factor belongs to the componentwise top class. -/
lemma boolUnitTwoFactorization_hp :
    (MorphismProperty.pi (fun _ : Fin 2 => ⊤)) boolUnitTwoFactorization.p :=
  boolUnitTwoFactorization.hp

end AccessibleWFSProductChecks

end CategoryTheory.MorphismProperty
