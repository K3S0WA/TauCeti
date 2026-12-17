/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import TauCeti.CategoryTheory.Endofunctor.Pointed
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Weak factorization systems realized by functorial factorizations

This develops GKR Definition 2.1, footnote 3 and Lemma 3.1 for the one-law pointed and
copointed endofunctor structures. The realized left and right classes are retracts of the
first and second factors. No comonad, monad, accessibility or presentability structure is used.
-/

public section

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {L R : MorphismProperty C}


/-- Every specific first factor carries a coalgebra structure. -/
@[expose]
def HasFirstFactorCoalgebra (F : FunctorialFactorizationData L R) : Prop :=
  ∀ f : Arrow C, ∃ A : CopointedEndofunctor.Coalgebra (F.lFun) (F.copoint),
    A.obj = (F.lFun).obj f

/-- Every specific second factor carries an algebra structure. -/
@[expose]
def HasSecondFactorAlgebra (F : FunctorialFactorizationData L R) : Prop :=
  ∀ f : Arrow C, ∃ A : PointedEndofunctor.Algebra (F.rFun) (F.point),
    A.obj = (F.rFun).obj f

/-- Public introduction/elimination form of the faithful first-factor condition. -/
theorem hasFirstFactorCoalgebra_iff (F : FunctorialFactorizationData L R) :
    HasFirstFactorCoalgebra F ↔
      ∀ f : Arrow C, ∃ A : CopointedEndofunctor.Coalgebra F.lFun F.copoint,
        A.obj = F.lFun.obj f := Iff.rfl

/-- Public introduction/elimination form of the faithful second-factor condition. -/
theorem hasSecondFactorAlgebra_iff (F : FunctorialFactorizationData L R) :
    HasSecondFactorAlgebra F ↔
      ∀ f : Arrow C, ∃ A : PointedEndofunctor.Algebra F.rFun F.point,
        A.obj = F.rFun.obj f := Iff.rfl

/-- A lift of a first factor against its own second factor gives its coalgebra structure. -/
@[expose]
noncomputable def firstFactorCoalgebraOfLift (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app f) (F.p.app (F.lFun.obj f))) :
    CopointedEndofunctor.Coalgebra F.lFun F.copoint := by
  let sq : CommSq (F.i.app (F.lFun.obj f)) (F.i.app f)
      (F.p.app (F.lFun.obj f)) (𝟙 _) := ⟨by
    simpa using F.fac_app (f := F.lFun.obj f)⟩
  let l : sq.LiftStruct := (hlift.sq_hasLift sq).exists_lift.some
  exact
    { obj := F.lFun.obj f
      str := Arrow.homMk (𝟙 _) l.l ((Category.id_comp _).trans l.fac_left.symm)
      counit := by
        ext
        · exact Category.comp_id _
        · exact l.fac_right }

@[simp]
theorem firstFactorCoalgebraOfLift_obj (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app f) (F.p.app (F.lFun.obj f))) :
    (firstFactorCoalgebraOfLift F f hlift).obj = F.lFun.obj f := by
  dsimp [firstFactorCoalgebraOfLift]

@[simp]
theorem firstFactorCoalgebraOfLift_str_left (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app f) (F.p.app (F.lFun.obj f))) :
    (firstFactorCoalgebraOfLift F f hlift).str.left = 𝟙 f.left := by
  dsimp [firstFactorCoalgebraOfLift]
  rfl

/-- A lift of the first factor of a second factor against that second factor gives an algebra. -/
@[expose]
noncomputable def secondFactorAlgebraOfLift (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app (F.rFun.obj f)) (F.p.app f)) :
    PointedEndofunctor.Algebra F.rFun F.point := by
  let sq : CommSq (𝟙 _) (F.i.app (F.rFun.obj f))
      (F.p.app f) (F.p.app (F.rFun.obj f)) := ⟨by
    simpa using (F.fac_app (f := F.rFun.obj f)).symm⟩
  let l : sq.LiftStruct := (hlift.sq_hasLift sq).exists_lift.some
  exact
    { obj := F.rFun.obj f
      str := Arrow.homMk l.l (𝟙 _) (l.fac_right.trans (Category.comp_id _).symm)
      unit := by
        ext
        · exact l.fac_left
        · exact Category.comp_id _ }

@[simp]
theorem secondFactorAlgebraOfLift_obj (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app (F.rFun.obj f)) (F.p.app f)) :
    (secondFactorAlgebraOfLift F f hlift).obj = F.rFun.obj f := by
  dsimp [secondFactorAlgebraOfLift]

@[simp]
theorem secondFactorAlgebraOfLift_str_right (F : FunctorialFactorizationData L R) (f : Arrow C)
    (hlift : HasLiftingProperty (F.i.app (F.rFun.obj f)) (F.p.app f)) :
    (secondFactorAlgebraOfLift F f hlift).str.right = 𝟙 f.right := by
  dsimp [secondFactorAlgebraOfLift]
  rfl

/-- A weak factorization system gives a coalgebra structure on each specific first factor. -/
@[expose]
noncomputable def firstFactorCoalgebraOfWFS (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    CopointedEndofunctor.Coalgebra F.lFun F.copoint := by
  let _ := h
  exact firstFactorCoalgebraOfLift F f
    (hasLiftingProperty_of_wfs _ _ (F.hi f) (F.hp _))

@[simp]
theorem firstFactorCoalgebraOfWFS_obj (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    (firstFactorCoalgebraOfWFS F h f).obj = F.lFun.obj f := by
  dsimp [firstFactorCoalgebraOfWFS, firstFactorCoalgebraOfLift]

@[simp]
theorem firstFactorCoalgebraOfWFS_str_left (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    (firstFactorCoalgebraOfWFS F h f).str.left = 𝟙 f.left := by
  dsimp [firstFactorCoalgebraOfWFS, firstFactorCoalgebraOfLift]
  rfl

/-- A weak factorization system gives an algebra structure on each specific second factor. -/
@[expose]
noncomputable def secondFactorAlgebraOfWFS (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    PointedEndofunctor.Algebra F.rFun F.point := by
  let _ := h
  exact secondFactorAlgebraOfLift F f
    (hasLiftingProperty_of_wfs _ _ (F.hi _) (F.hp f))

@[simp]
theorem secondFactorAlgebraOfWFS_obj (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    (secondFactorAlgebraOfWFS F h f).obj = F.rFun.obj f := by
  dsimp [secondFactorAlgebraOfWFS, secondFactorAlgebraOfLift]

@[simp]
theorem secondFactorAlgebraOfWFS_str_right (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) (f : Arrow C) :
    (secondFactorAlgebraOfWFS F h f).str.right = 𝟙 f.right := by
  dsimp [secondFactorAlgebraOfWFS, secondFactorAlgebraOfLift]
  rfl

/-- The named forward construction gives the existential first-factor condition. -/
theorem hasFirstFactorCoalgebra_of_wfs (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) : HasFirstFactorCoalgebra F := by
  intro f
  exact ⟨firstFactorCoalgebraOfWFS F h f, firstFactorCoalgebraOfWFS_obj F h f⟩

/-- The named forward construction gives the existential second-factor condition. -/
theorem hasSecondFactorAlgebra_of_wfs (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) : HasSecondFactorAlgebra F := by
  intro f
  exact ⟨secondFactorAlgebraOfWFS F h f, secondFactorAlgebraOfWFS_obj F h f⟩

/-- Cloven structures on the specific factors give the left lifting property between them. -/
theorem hasLiftingProperty_first_second (F : FunctorialFactorizationData L R)
    (hL : HasFirstFactorCoalgebra F) (hR : HasSecondFactorAlgebra F) (f g : Arrow C) :
    HasLiftingProperty (F.i.app f) (F.p.app g) := by
  obtain ⟨⟨X, δ, hδ⟩, rfl⟩ := hL f
  obtain ⟨⟨Y, μ, hμ⟩, rfl⟩ := hR g
  have hδleft : δ.left = 𝟙 _ :=
    (Category.comp_id _).symm.trans (congrArg (fun φ ↦ φ.left) hδ)
  have hδright : δ.right ≫ F.p.app (F.lFun.obj f) = 𝟙 _ :=
    congrArg (fun φ ↦ φ.right) hδ
  have hμleft : F.i.app (F.rFun.obj g) ≫ μ.left = 𝟙 _ :=
    congrArg (fun φ ↦ φ.left) hμ
  have hμright : μ.right = 𝟙 _ :=
    (Category.id_comp _).symm.trans (congrArg (fun φ ↦ φ.right) hμ)
  have hδw : F.i.app f ≫ δ.right = F.i.app (F.lFun.obj f) :=
    δ.w.symm.trans ((congrArg
      (fun q ↦ q ≫ (F.lFun.obj (F.lFun.obj f)).hom) hδleft).trans (Category.id_comp _))
  have hμw : μ.left ≫ F.p.app g = F.p.app (F.rFun.obj g) :=
    μ.w.trans ((congrArg
      (fun q ↦ (F.rFun.obj (F.rFun.obj g)).hom ≫ q) hμright).trans (Category.comp_id _))
  constructor
  intro a b sq
  let φ : F.lFun.obj f ⟶ F.rFun.obj g := Arrow.homMk a b sq.w
  have hφleft : φ.left = a := rfl
  have hφright : φ.right = b := rfl
  let l := δ.right ≫ F.Z.map φ ≫ μ.left
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · dsimp only [l]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun q ↦ q ≫ (F.Z.map φ ≫ μ.left)) hδw).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun q ↦ q ≫ μ.left) (F.i.naturality φ).symm).trans ?_
    refine (congrArg
      (fun q ↦ (q ≫ F.i.app (F.rFun.obj g)) ≫ μ.left) hφleft).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q ↦ a ≫ q) hμleft).trans (Category.comp_id _))
  · dsimp only [l]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun q ↦ δ.right ≫ q) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (fun q ↦ δ.right ≫ (F.Z.map φ ≫ q)) hμw).trans ?_
    refine (congrArg (fun q ↦ δ.right ≫ q) (F.p.naturality φ)).trans ?_
    refine (congrArg
      (fun q ↦ δ.right ≫ (F.p.app (F.lFun.obj f) ≫ q)) hφright).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun q ↦ q ≫ b) hδright).trans (Category.id_comp _)

/-- The left class realized by `F`: retracts of its first factors. -/
@[expose]
def leftRetracts (F : FunctorialFactorizationData L R) : MorphismProperty C :=
  fun _ _ l ↦ ∃ f : Arrow C, Nonempty (RetractArrow l (F.i.app f))

/-- The right class realized by `F`: retracts of its second factors. -/
@[expose]
def rightRetracts (F : FunctorialFactorizationData L R) : MorphismProperty C :=
  fun _ _ r ↦ ∃ f : Arrow C, Nonempty (RetractArrow r (F.p.app f))

/-- Membership in the realized left class is a retract presentation. -/
theorem mem_leftRetracts_iff (F : FunctorialFactorizationData L R)
    {X Y : C} (l : X ⟶ Y) :
    F.leftRetracts l ↔ ∃ f : Arrow C, Nonempty (RetractArrow l (F.i.app f)) := Iff.rfl

/-- Membership in the realized right class is a retract presentation. -/
theorem mem_rightRetracts_iff (F : FunctorialFactorizationData L R)
    {X Y : C} (r : X ⟶ Y) :
    F.rightRetracts r ↔ ∃ f : Arrow C, Nonempty (RetractArrow r (F.p.app f)) := Iff.rfl

/-- A first factor belongs to the realized left class by the identity retract. -/
theorem firstFactor_mem_leftRetracts (F : FunctorialFactorizationData L R) (f : Arrow C) :
    F.leftRetracts (F.i.app f) := ⟨f, ⟨Retract.refl _⟩⟩

/-- A second factor belongs to the realized right class by the identity retract. -/
theorem secondFactor_mem_rightRetracts (F : FunctorialFactorizationData L R) (f : Arrow C) :
    F.rightRetracts (F.p.app f) := ⟨f, ⟨Retract.refl _⟩⟩

/-- The same computational factorization, with its realized classes as enclosing properties. -/
@[expose]
def realizedData (F : FunctorialFactorizationData L R) :
    FunctorialFactorizationData F.leftRetracts F.rightRetracts where
  Z := F.Z
  i := F.i
  p := F.p
  fac := F.fac
  hi := F.firstFactor_mem_leftRetracts
  hp := F.secondFactor_mem_rightRetracts

/-- The first-factor endofunctor does not depend on the enclosing class proofs. -/
@[simp]
theorem realizedData_lFun (F : FunctorialFactorizationData L R) :
    F.realizedData.lFun = F.lFun := by
  rfl

/-- The second-factor endofunctor does not depend on the enclosing class proofs. -/
@[simp]
theorem realizedData_rFun (F : FunctorialFactorizationData L R) :
    F.realizedData.rFun = F.rFun := by
  rfl

/-- The copoint does not depend on the enclosing class proofs. -/
@[simp]
theorem realizedData_copoint (F : FunctorialFactorizationData L R) :
    F.realizedData.copoint = F.copoint := by
  rfl

/-- The point does not depend on the enclosing class proofs. -/
@[simp]
theorem realizedData_point (F : FunctorialFactorizationData L R) :
    F.realizedData.point = F.point := by
  rfl

/-- The realized left class is closed under retracts by transitivity of retract presentations. -/
theorem leftRetractsIsStableUnderRetracts (F : FunctorialFactorizationData L R) :
    F.leftRetracts.IsStableUnderRetracts where
  of_retract h hg := by
    obtain ⟨f, ⟨hf⟩⟩ := hg
    exact ⟨f, ⟨h.trans hf⟩⟩

/-- The realized right class is closed under retracts by transitivity of retract presentations. -/
theorem rightRetractsIsStableUnderRetracts (F : FunctorialFactorizationData L R) :
    F.rightRetracts.IsStableUnderRetracts where
  of_retract h hg := by
    obtain ⟨f, ⟨hf⟩⟩ := hg
    exact ⟨f, ⟨h.trans hf⟩⟩

/-- Cloven factor structures imply the source-faithful realized weak factorization system. -/
theorem isWeakFactorizationSystem_realized_of_cloven (F : FunctorialFactorizationData L R)
    (hL : HasFirstFactorCoalgebra F) (hR : HasSecondFactorAlgebra F) :
    IsWeakFactorizationSystem F.leftRetracts F.rightRetracts := by
  let hFactorization : F.leftRetracts.HasFactorization F.rightRetracts :=
    ⟨fun f ↦ ⟨F.realizedData.factorizationData f⟩⟩
  refine @IsWeakFactorizationSystem.mk' _ _ _ _ hFactorization
    (leftRetractsIsStableUnderRetracts F) (rightRetractsIsStableUnderRetracts F) ?_
  intro A B X Y l r hl hr
  obtain ⟨f, ⟨hf⟩⟩ := hl
  obtain ⟨g, ⟨hg⟩⟩ := hr
  have hbase : HasLiftingProperty (F.i.app f) (F.p.app g) :=
    hasLiftingProperty_first_second F hL hR f g
  have hright : HasLiftingProperty (F.i.app f) r :=
    @RetractArrow.rightLiftingProperty _ _ _ _ _ _ _ _ _ _ hg _ hbase
  exact @RetractArrow.leftLiftingProperty _ _ _ _ _ _ _ _ _ _ hf _ hright

/-- The necessary and sufficient cloven-factor characterization of the realized WFS. -/
theorem isWeakFactorizationSystem_realized_iff (F : FunctorialFactorizationData L R) :
    IsWeakFactorizationSystem F.leftRetracts F.rightRetracts ↔
      HasFirstFactorCoalgebra F ∧ HasSecondFactorAlgebra F := by
  constructor
  · intro h
    constructor
    · intro f
      have hlift : HasLiftingProperty (F.i.app f) (F.p.app (F.lFun.obj f)) :=
        (h.llp.symm ▸ F.firstFactor_mem_leftRetracts f) _
          (F.secondFactor_mem_rightRetracts (F.lFun.obj f))
      exact ⟨firstFactorCoalgebraOfLift F f hlift, firstFactorCoalgebraOfLift_obj F f hlift⟩
    · intro f
      have hlift : HasLiftingProperty (F.i.app (F.rFun.obj f)) (F.p.app f) :=
        (h.llp.symm ▸ F.firstFactor_mem_leftRetracts (F.rFun.obj f)) _
          (F.secondFactor_mem_rightRetracts f)
      exact ⟨secondFactorAlgebraOfLift F f hlift, secondFactorAlgebraOfLift_obj F f hlift⟩
  · rintro ⟨hL, hR⟩
    exact isWeakFactorizationSystem_realized_of_cloven F hL hR

/-- If `F` factors a WFS on the original classes, its left class is the realized retract class. -/
theorem eq_leftRetracts_of_wfs (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) : L = F.leftRetracts := by
  apply le_antisymm
  · intro X Y l hl
    have hlift : HasLiftingProperty l (F.p.app (Arrow.mk l)) :=
      (h.llp.symm ▸ hl) _ (F.hp _)
    let _ := hlift
    exact ⟨Arrow.mk l, ⟨RetractArrow.ofLeftLiftingProperty F.fac_app⟩⟩
  · intro X Y l hl
    rw [← h.llp]
    obtain ⟨f, ⟨hf⟩⟩ := hl
    exact MorphismProperty.of_retract hf (h.llp.symm ▸ F.hi f)

/-- If `F` factors a WFS on the original classes, its right class is the realized retract class. -/
theorem eq_rightRetracts_of_wfs (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) : R = F.rightRetracts := by
  apply le_antisymm
  · intro X Y r hr
    have hi : L (F.i.app (Arrow.mk r)) := F.hi _
    have hi' : R.llp (F.i.app (Arrow.mk r)) := h.llp.symm ▸ hi
    have hlift : HasLiftingProperty (F.i.app (Arrow.mk r)) r := hi' _ hr
    let _ := hlift
    exact ⟨Arrow.mk r,
      ⟨RetractArrow.ofRightLiftingProperty (F.fac_app (f := Arrow.mk r))⟩⟩
  · intro X Y r hr
    rw [← h.rlp]
    obtain ⟨f, ⟨hf⟩⟩ := hr
    exact MorphismProperty.of_retract hf (h.rlp.symm ▸ F.hp f)

/-- Footnote 3: a functorial factorization realizes at most one weak factorization system. -/
theorem eq_realizedClasses_of_wfs (F : FunctorialFactorizationData L R)
    (h : IsWeakFactorizationSystem L R) : L = F.leftRetracts ∧ R = F.rightRetracts :=
  ⟨eq_leftRetracts_of_wfs F h, eq_rightRetracts_of_wfs F h⟩

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
