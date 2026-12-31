/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.CohomologyTheory

/-!
# Unreduced homology theories on CW pairs

An **unreduced homology theory** on CW pairs with values in a category `C` with zero morphisms
(`TauCeti.UnreducedHomologyTheory`) consists of covariant functors `Eₙ` on `TauCeti.CWPair`, one for
every integer `n`, and natural connecting maps `∂ : Eₙ₊₁(X, A) ⟶ Eₙ(A, ∅)` of degree `-1`, subject
to homotopy invariance, exactness of the sequence of a pair, excision `Eₙ(A, A ∩ B) ≅ Eₙ(X, B)` for
a CW complex `X = A ∪ B` that is the union of two subcomplexes, and additivity: disjoint unions of
pairs go to coproducts. No dimension axiom is imposed. The shape is that of Mathlib's
`TopPair.HomologyPretheory`, with the differences described in the file of
`TauCeti.UnreducedCohomologyTheory`. A map of theories is an isomorphism if it is one on every CW
pair in every degree (`TauCeti.UnreducedHomologyTheory.isIso_iff_isIso_app`).

As for `TauCeti.ReducedHomologyTheory.op`, a homology theory with values in `C` is a cohomology
theory with values in `Cᵒᵖ` **with the same grading**: the opposite of `∂ : Eₙ₊₁(X, A) ⟶ Eₙ(A)` is a
morphism `Eₙ(A) ⟶ Eₙ₊₁(X, A)` of `Cᵒᵖ`, a connecting map of degree `+1`. No sign is inserted.
`TauCeti.UnreducedHomologyTheory.opEquiv` is the resulting equivalence of categories
`(UnreducedHomologyTheory C)ᵒᵖ ≌ UnreducedCohomologyTheory Cᵒᵖ`.

In a balanced preadditive category, a CW pair `(X, A)` with a retraction `X ⟶ A` splits as
`Eₙ(X) ≅ Eₙ(A) ⊞ Eₙ(X, A)` (`TauCeti.UnreducedHomologyTheory.isoBiprodOfRetraction`). For a pointed
CW complex this is the split augmentation `Eₙ(X) ≅ Eₙ(*) ⊞ Eₙ(X, *)`
(`TauCeti.UnreducedHomologyTheory.augmentationIso`).

## References

* A. Hatcher, *Algebraic Topology*, §2.3, pp. 160–161 (the axioms for homology).
* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 13, §1, p. 96, gives the
  homology axioms for CW pairs with a dimension axiom. Page 107 allows its omission.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

/-- An **unreduced homology theory** on CW pairs with values in `C`: covariant functors `Eₙ` on CW
pairs, for every integer `n`, with natural connecting maps `Eₙ₊₁(X, A) ⟶ Eₙ(A)`, homotopy invariant,
exact on pairs, with excision for two subcomplexes covering a CW complex, and taking disjoint unions
to coproducts. Here `Eₙ(A)` is `Eₙ(A, ∅)`. -/
structure UnreducedHomologyTheory (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The functor `(X, A) ↦ Eₙ(X, A)` in degree `n`. -/
  E (n : ℤ) : CWPair.{u} ⥤ C
  /-- The natural connecting map `Eₙ₊₁(X, A) ⟶ Eₙ(A, ∅)`, of degree `-1`. -/
  δ (n : ℤ) : E (n + 1) ⟶ CWPair.subspace ⋙ E n
  /-- **Homotopy invariance.** Homotopic maps of pairs induce the same map. -/
  map_eq_of_homotopic (n : ℤ) {X Y : CWPair.{u}} {f g : X ⟶ Y}
    (h : TopPair.Homotopic f.hom g.hom) : (E n).map f = (E n).map g
  /-- **Exactness** of `Eₙ(A) → Eₙ(X) → Eₙ(X, A)`. -/
  exact_ambient (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((E n).map (CWPair.subspaceι.app X))
      ((E n).map (CWPair.ambientπ.app X))).Exact
  /-- **Exactness** of `Eₙ₊₁(X, A) → Eₙ(A) → Eₙ(X)`. -/
  exact_subspace (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((δ n).app X) ((E n).map (CWPair.subspaceι.app X))).Exact
  /-- **Exactness** of `Eₙ₊₁(X) → Eₙ₊₁(X, A) → Eₙ(A)`. -/
  exact_pair (n : ℤ) (X : CWPair.{u}) :
    (ComposableArrows.mk₂ ((E (n + 1)).map (CWPair.ambientπ.app X)) ((δ n).app X)).Exact
  /-- **Excision.** If a Hausdorff CW complex `X` is the union of subcomplexes `A` and `B`, then
  the inclusion induces an isomorphism `Eₙ(A, A ∩ B) ≅ Eₙ(X, B)`. -/
  isIso_map_excision (n : ℤ) (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]
    (A B : CWComplex.Subcomplex (univ : Set X)) (h : (A : Set X) ∪ B = univ) :
    IsIso ((E n).map (CWPair.excision A B))
  /-- **Additivity.** For `ι : Type u` in the CW carrier universe, the inclusions of the summands
  exhibit `Eₙ(⨿ᵢ (Xᵢ, Aᵢ))` as the coproduct of the `Eₙ(Xᵢ, Aᵢ)`. -/
  sigmaIsColimit (n : ℤ) {ι : Type u} (X : ι → CWPair.{u}) :
    IsColimit (Cofan.mk ((E n).obj (CWPair.sigma X)) fun i ↦ (E n).map (CWPair.sigmaι X i))

namespace UnreducedHomologyTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A **morphism of unreduced homology theories**: natural transformations `Eₙ ⟶ Fₙ` in every
degree commuting with the connecting maps. -/
@[ext]
structure Hom (E F : UnreducedHomologyTheory.{u} C) where
  /-- The natural transformation in degree `n`. -/
  hom (n : ℤ) : E.E n ⟶ F.E n
  /-- The natural transformations commute with the connecting maps. -/
  comm (n : ℤ) : E.δ n ≫ CWPair.subspace.whiskerLeft (hom n) = hom (n + 1) ≫ F.δ n := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (UnreducedHomologyTheory.{u} C) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom n := f.hom n ≫ g.hom n }

variable {E F : UnreducedHomologyTheory.{u} C}

@[ext]
lemma hom_ext {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g :=
  Hom.ext (funext h)

/-- A morphism of unreduced homology theories commutes with the connecting map of a CW pair. -/
@[reassoc (attr := simp)]
lemma Hom.comm_app (f : E ⟶ F) (n : ℤ) (X : CWPair.{u}) :
    (E.δ n).app X ≫ (f.hom n).app (CWPair.subspace.obj X) =
      (f.hom (n + 1)).app X ≫ (F.δ n).app X :=
  congr($(f.comm n).app X)

/-- Evaluation of theories and their morphisms in a single degree. -/
@[expose, simps]
def eval (C : Type*) [Category* C] [HasZeroMorphisms C] (n : ℤ) :
    UnreducedHomologyTheory.{u} C ⥤ CWPair.{u} ⥤ C where
  obj E := E.E n
  map f := f.hom n

instance (f : E ⟶ F) [IsIso f] (n : ℤ) : IsIso (f.hom n) :=
  (eval C n).map_isIso f

/-! ### Duality with cohomology in the opposite category -/

/-- A homology theory with values in `C` gives a cohomology theory with values in `Cᵒᵖ`,
without changing the degree. -/
@[expose, simps E δ]
def op (E : UnreducedHomologyTheory.{u} C) : UnreducedCohomologyTheory.{u} Cᵒᵖ where
  E n := (E.E n).op
  δ n := NatTrans.op (E.δ n)
  map_eq_of_homotopic n _ _ _ _ h := congrArg Quiver.Hom.op (E.map_eq_of_homotopic n h)
  exact_ambient n X := ((E.exact_ambient n X).exact 0).op.exact_toComposableArrows
  exact_subspace n X := ((E.exact_subspace n X).exact 0).op.exact_toComposableArrows
  exact_pair n X := ((E.exact_pair n X).exact 0).op.exact_toComposableArrows
  isIso_map_excision n X _ _ A B h := by
    have := E.isIso_map_excision n X A B h
    rw [Functor.op_map, Quiver.Hom.unop_op]
    infer_instance
  sigmaIsLimit n _ X := Cofan.IsColimit.op (E.sigmaIsColimit n X)

end UnreducedHomologyTheory

namespace UnreducedCohomologyTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Recover a covariant homology theory from a cohomology theory in the opposite category. -/
@[expose, simps E δ]
def unop (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) : UnreducedHomologyTheory.{u} C where
  E n := (E.E n).unop
  δ n :=
    { app X := ((E.δ n).app (Opposite.op X)).unop
      naturality _ _ f := Quiver.Hom.op_inj ((E.δ n).naturality f.op).symm }
  map_eq_of_homotopic n _ _ _ _ h := congrArg Quiver.Hom.unop (E.map_eq_of_homotopic n h)
  exact_ambient n X := ((E.exact_ambient n X).exact 0).unop.exact_toComposableArrows
  exact_subspace n X := ((E.exact_subspace n X).exact 0).unop.exact_toComposableArrows
  exact_pair n X := ((E.exact_pair n X).exact 0).unop.exact_toComposableArrows
  isIso_map_excision n X _ _ A B h := by
    have := E.isIso_map_excision n X A B h
    rw [Functor.unop_map]
    infer_instance
  sigmaIsColimit n _ X :=
    isColimitOfIsColimitCofanMkObj (opOp C) _ _ (Fan.IsLimit.op (E.sigmaIsLimit n X))

/-- Passing to the opposite target and back preserves each degree and connecting map. -/
def unopOpIso (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) : E.unop.op ≅ E where
  hom :=
    { hom n := (E.E n).unopOpIso.hom
      comm _ := NatTrans.ext <| funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm }
  inv :=
    { hom n := (E.E n).unopOpIso.inv
      comm _ := NatTrans.ext <| funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm }
  hom_inv_id := hom_ext fun n ↦ (E.E n).unopOpIso.hom_inv_id
  inv_hom_id := hom_ext fun n ↦ (E.E n).unopOpIso.inv_hom_id

@[simp]
lemma unopOpIso_hom_hom (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    E.unopOpIso.hom.hom n = 𝟙 (E.E n) :=
  NatTrans.ext (funext fun X ↦ Functor.unopOpIso_hom_app (E.E n) X)

@[simp]
lemma unopOpIso_inv_hom (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    E.unopOpIso.inv.hom n = 𝟙 (E.E n) :=
  NatTrans.ext (funext fun X ↦ Functor.unopOpIso_inv_app (E.E n) X)

end UnreducedCohomologyTheory

namespace UnreducedHomologyTheory

variable (C : Type*) [Category* C] [HasZeroMorphisms C]

/-- Passing to the opposite target is contravariantly functorial in the theory. -/
@[expose, simps obj]
def opFunctor : (UnreducedHomologyTheory.{u} C)ᵒᵖ ⥤ UnreducedCohomologyTheory.{u} Cᵒᵖ where
  obj E := E.unop.op
  map f :=
    { hom n := NatTrans.op (f.unop.hom n)
      comm n := NatTrans.ext <| funext fun X ↦
        congrArg Quiver.Hom.op (f.unop.comm_app n X.unop).symm }
  map_id _ := UnreducedCohomologyTheory.hom_ext fun _ ↦ NatTrans.op_id _
  map_comp _ _ := UnreducedCohomologyTheory.hom_ext fun _ ↦ NatTrans.op_comp _ _

@[simp]
lemma opFunctor_map_hom {E F : (UnreducedHomologyTheory.{u} C)ᵒᵖ} (f : E ⟶ F) (n : ℤ) :
    ((opFunctor C).map f).hom n = NatTrans.op (f.unop.hom n) :=
  (rfl)

/-- A cohomology-theory map `E ⟶ F` induces a homology-theory map `F.unop ⟶ E.unop`. -/
@[expose, simps obj]
def unopFunctor : UnreducedCohomologyTheory.{u} Cᵒᵖ ⥤ (UnreducedHomologyTheory.{u} C)ᵒᵖ where
  obj E := Opposite.op E.unop
  map f := Quiver.Hom.op
    { hom n := NatTrans.unop (f.hom n)
      comm n := NatTrans.ext <| funext fun X ↦
        congrArg Quiver.Hom.unop (f.comm_app n (Opposite.op X)).symm }
  map_id _ := Quiver.Hom.unop_inj (hom_ext fun _ ↦ NatTrans.unop_id _)
  map_comp _ _ := Quiver.Hom.unop_inj (hom_ext fun _ ↦ NatTrans.unop_comp _ _)

@[simp]
lemma unopFunctor_map_unop_hom {E F : UnreducedCohomologyTheory.{u} Cᵒᵖ} (f : E ⟶ F) (n : ℤ) :
    ((unopFunctor C).map f).unop.hom n = NatTrans.unop (f.hom n) :=
  (rfl)

variable {C}

/-- Passing to the opposite target and back preserves each degree and connecting map. -/
def opUnopIso (E : UnreducedHomologyTheory.{u} C) : E.op.unop ≅ E where
  hom :=
    { hom n := (E.E n).opUnopIso.hom
      comm _ := NatTrans.ext <| funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm }
  inv :=
    { hom n := (E.E n).opUnopIso.inv
      comm _ := NatTrans.ext <| funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm }
  hom_inv_id := hom_ext fun n ↦ (E.E n).opUnopIso.hom_inv_id
  inv_hom_id := hom_ext fun n ↦ (E.E n).opUnopIso.inv_hom_id

@[simp]
lemma opUnopIso_hom_hom (E : UnreducedHomologyTheory.{u} C) (n : ℤ) :
    E.opUnopIso.hom.hom n = 𝟙 (E.E n) :=
  NatTrans.ext (funext fun X ↦ Functor.opUnopIso_hom_app (E.E n) X)

@[simp]
lemma opUnopIso_inv_hom (E : UnreducedHomologyTheory.{u} C) (n : ℤ) :
    E.opUnopIso.inv.hom n = 𝟙 (E.E n) :=
  NatTrans.ext (funext fun X ↦ Functor.opUnopIso_inv_app (E.E n) X)

variable (C)

/-- **Unreduced homology theories are dual to unreduced cohomology theories** in the opposite
category, with the same grading. The unit and counit act by identities in each degree. -/
def opEquiv : (UnreducedHomologyTheory.{u} C)ᵒᵖ ≌ UnreducedCohomologyTheory.{u} Cᵒᵖ where
  functor := opFunctor C
  inverse := unopFunctor C
  unitIso := NatIso.ofComponents (fun E ↦ E.unop.opUnopIso.op) fun f ↦
    Quiver.Hom.unop_inj <| hom_ext fun n ↦ congrArg Quiver.Hom.unop
      ((Functor.opUnopEquiv CWPair C).unitIso.hom.naturality (f.unop.hom n).op)
  counitIso := NatIso.ofComponents (fun E ↦ E.unopOpIso) fun f ↦
    UnreducedCohomologyTheory.hom_ext fun n ↦
      (Functor.opUnopEquiv CWPair C).counitIso.hom.naturality (f.hom n)
  functor_unitIso_comp E := UnreducedCohomologyTheory.hom_ext fun n ↦
    (Functor.opUnopEquiv CWPair C).functor_unitIso_comp (Opposite.op (E.unop.E n))

@[simp]
lemma opEquiv_functor : (opEquiv.{u} C).functor = opFunctor C :=
  (rfl)

@[simp]
lemma opEquiv_inverse : (opEquiv.{u} C).inverse = unopFunctor C :=
  (rfl)

/-- A map of unreduced homology theories is invertible precisely when it is invertible on every CW
pair in every degree. -/
lemma isIso_iff_isIso_app {C : Type*} [Category* C] [HasZeroMorphisms C]
    {E F : UnreducedHomologyTheory.{u} C} (f : E ⟶ F) :
    IsIso f ↔ ∀ n X, IsIso ((f.hom n).app X) := by
  have : (opFunctor C).IsEquivalence := (opEquiv C).isEquivalence_functor
  rw [← isIso_op_iff, ← isIso_iff_of_reflects_iso _ (opFunctor C),
    UnreducedCohomologyTheory.isIso_iff_isIso_app]
  exact forall_congr' fun n ↦ ⟨fun h X ↦ (isIso_op_iff _).1 (h (Opposite.op X)),
    fun h X ↦ (isIso_op_iff _).2 (h X.unop)⟩

-- At the abstract equivalence's endpoints the degreewise identities are transports.
@[simp]
lemma opEquiv_unitIso_hom_app_unop_hom (E : (UnreducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.hom.app E).unop.hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unop.opUnopIso_hom_hom n

@[simp]
lemma opEquiv_unitIso_inv_app_unop_hom (E : (UnreducedHomologyTheory.{u} C)ᵒᵖ) (n : ℤ) :
    ((opEquiv C).unitIso.inv.app E).unop.hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unop.opUnopIso_inv_hom n

@[simp]
lemma opEquiv_counitIso_hom_app_hom (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.hom.app E).hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unopOpIso_hom_hom n

@[simp]
lemma opEquiv_counitIso_inv_app_hom (E : UnreducedCohomologyTheory.{u} Cᵒᵖ) (n : ℤ) :
    ((opEquiv C).counitIso.inv.app E).hom n =
      eqToHom (by rw [Functor.comp_obj, opEquiv_functor, opEquiv_inverse]; rfl) :=
  E.unopOpIso_inv_hom n

end UnreducedHomologyTheory

/-! ### Splittings of the homology of a pair -/

namespace UnreducedHomologyTheory

variable {C : Type*} [Category* C] [Preadditive C]
  (E : UnreducedHomologyTheory.{u} C) (n : ℤ)

/-- If `Eₙ(A) ⟶ Eₙ(X)` is a monomorphism, then `Eₙ₊₁(X) ⟶ Eₙ₊₁(X, A)` is an epimorphism. -/
lemma epi_map_ambientπ_of_mono (X : CWPair.{u}) [Mono ((E.E n).map (CWPair.subspaceι.app X))] :
    Epi ((E.E (n + 1)).map (CWPair.ambientπ.app X)) :=
  ((E.exact_pair n X).exact 0).epi_f <|
    zero_of_comp_mono ((E.E n).map (CWPair.subspaceι.app X))
      ((E.exact_subspace n X).toIsComplex.zero 0)

/-- The short complex `Eₙ(A) → Eₙ(X) → Eₙ(X, A)` of a CW pair `(X, A)`. -/
abbrev pairShortComplex (X : CWPair.{u}) : ShortComplex C :=
  .mk ((E.E n).map (CWPair.subspaceι.app X)) ((E.E n).map (CWPair.ambientπ.app X))
    ((E.exact_ambient n X).toIsComplex.zero 0)

section HomologyRetraction

variable [Balanced C] {X : CWPair.{u}}
  (ρ : (E.E n).obj (CWPair.ambient.obj X) ⟶ (E.E n).obj (CWPair.subspace.obj X))
  (hρ : (E.E n).map (CWPair.subspaceι.app X) ≫ ρ = 𝟙 _)
  [Epi ((E.E n).map (CWPair.ambientπ.app X))]

/-- A retraction `ρ` of `Eₙ(A) ⟶ Eₙ(X)` splits the sequence `Eₙ(A) → Eₙ(X) → Eₙ(X, A)` of a CW
pair `(X, A)` if its second map is an epimorphism. By `epi_map_ambientπ_of_mono`, this is so if
`Eₙ₋₁(A) ⟶ Eₙ₋₁(X)` is a monomorphism. -/
def pairSplittingOfRetraction : (E.pairShortComplex n X).Splitting :=
  .ofExactOfRetraction _ ((E.exact_ambient n X).exact 0) ρ hρ ‹_›

@[simp]
lemma pairSplittingOfRetraction_r : (E.pairSplittingOfRetraction n ρ hρ).r = ρ := (rfl)

variable [HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj X)) ((E.E n).obj X)]

/-- The decomposition `Eₙ(X) ≅ Eₙ(A) ⊞ Eₙ(X, A)` of the homology of a CW pair `(X, A)` given by a
retraction `ρ` of `Eₙ(A) ⟶ Eₙ(X)`. The projections are `ρ` and the map induced by
`(X, ∅) ⟶ (X, A)`. -/
def isoBiprodOfHomologyRetraction :
    (E.E n).obj (CWPair.ambient.obj X) ≅
      (E.E n).obj (CWPair.subspace.obj X) ⊞ (E.E n).obj X :=
  have : HasBinaryBiproduct (E.pairShortComplex n X).X₁ (E.pairShortComplex n X).X₃ :=
    inferInstanceAs
      (HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj X)) ((E.E n).obj X))
  (E.pairSplittingOfRetraction n ρ hρ).isoBinaryBiproduct

@[reassoc (attr := simp)]
lemma isoBiprodOfHomologyRetraction_hom_fst :
    (E.isoBiprodOfHomologyRetraction n ρ hρ).hom ≫ biprod.fst = ρ := by
  simp [isoBiprodOfHomologyRetraction]

@[reassoc (attr := simp)]
lemma isoBiprodOfHomologyRetraction_hom_snd :
    (E.isoBiprodOfHomologyRetraction n ρ hρ).hom ≫ biprod.snd =
      (E.E n).map (CWPair.ambientπ.app X) := by
  simp [isoBiprodOfHomologyRetraction]

/-- The inclusion of the first summand is induced by the inclusion of the subspace. -/
@[reassoc (attr := simp)]
lemma inl_isoBiprodOfHomologyRetraction_inv :
    biprod.inl ≫ (E.isoBiprodOfHomologyRetraction n ρ hρ).inv =
      (E.E n).map (CWPair.subspaceι.app X) := by
  simp [isoBiprodOfHomologyRetraction]

/-- The splitting is natural in maps of pairs that commute with the retractions. -/
@[reassoc]
theorem isoBiprodOfHomologyRetraction_hom_naturality {Y : CWPair.{u}}
    [Epi ((E.E n).map (CWPair.ambientπ.app Y))]
    [HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj Y)) ((E.E n).obj Y)]
    (ρ' : (E.E n).obj (CWPair.ambient.obj Y) ⟶ (E.E n).obj (CWPair.subspace.obj Y))
    (hρ' : (E.E n).map (CWPair.subspaceι.app Y) ≫ ρ' = 𝟙 _) (f : X ⟶ Y)
    (hf : (E.E n).map (CWPair.ambient.map f) ≫ ρ' = ρ ≫ (E.E n).map (CWPair.subspace.map f)) :
    (E.E n).map (CWPair.ambient.map f) ≫ (E.isoBiprodOfHomologyRetraction n ρ' hρ').hom =
      (E.isoBiprodOfHomologyRetraction n ρ hρ).hom ≫
        biprod.map ((E.E n).map (CWPair.subspace.map f)) ((E.E n).map f) := by
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, isoBiprodOfHomologyRetraction_hom_fst, biprod.map_fst,
      isoBiprodOfHomologyRetraction_hom_fst_assoc, hf]
  · simp only [Category.assoc, isoBiprodOfHomologyRetraction_hom_snd, biprod.map_snd,
      isoBiprodOfHomologyRetraction_hom_snd_assoc, ← Functor.map_comp,
      CWPair.ambientπ.naturality, Functor.id_map]

end HomologyRetraction

section Retraction

variable {X : CWPair.{u}} (r : CWPair.ambient.obj X ⟶ CWPair.subspace.obj X)
  (hr : CWPair.subspaceι.app X ≫ r = 𝟙 _)

include hr in
private lemma map_subspaceι_comp_map_retraction :
    (E.E n).map (CWPair.subspaceι.app X) ≫ (E.E n).map r = 𝟙 _ := by
  rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]

include hr in
/-- If the inclusion `A → X` has a retraction, then `Eₙ(X) ⟶ Eₙ(X, A)` is an epimorphism. -/
lemma epi_map_ambientπ_of_retraction : Epi ((E.E n).map (CWPair.ambientπ.app X)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have : IsSplitMono ((E.E m).map (CWPair.subspaceι.app X)) :=
    .mk' ⟨_, E.map_subspaceι_comp_map_retraction m r hr⟩
  exact E.epi_map_ambientπ_of_mono m X

variable [Balanced C] [HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj X)) ((E.E n).obj X)]

/-- The decomposition `Eₙ(X) ≅ Eₙ(A) ⊞ Eₙ(X, A)` of the homology of a CW pair `(X, A)` with a
retraction `r : X ⟶ A` of the inclusion. The projections are induced by `r` and by
`(X, ∅) ⟶ (X, A)`. -/
def isoBiprodOfRetraction :
    (E.E n).obj (CWPair.ambient.obj X) ≅
      (E.E n).obj (CWPair.subspace.obj X) ⊞ (E.E n).obj X :=
  have := E.epi_map_ambientπ_of_retraction n r hr
  E.isoBiprodOfHomologyRetraction n ((E.E n).map r) (E.map_subspaceι_comp_map_retraction n r hr)

@[reassoc (attr := simp)]
lemma isoBiprodOfRetraction_hom_fst :
    (E.isoBiprodOfRetraction n r hr).hom ≫ biprod.fst = (E.E n).map r :=
  have := E.epi_map_ambientπ_of_retraction n r hr
  E.isoBiprodOfHomologyRetraction_hom_fst n _ _

@[reassoc (attr := simp)]
lemma isoBiprodOfRetraction_hom_snd :
    (E.isoBiprodOfRetraction n r hr).hom ≫ biprod.snd = (E.E n).map (CWPair.ambientπ.app X) :=
  have := E.epi_map_ambientπ_of_retraction n r hr
  E.isoBiprodOfHomologyRetraction_hom_snd n _ _

/-- The inclusion of the first summand is induced by the inclusion of the subspace. -/
@[reassoc (attr := simp)]
lemma inl_isoBiprodOfRetraction_inv :
    biprod.inl ≫ (E.isoBiprodOfRetraction n r hr).inv = (E.E n).map (CWPair.subspaceι.app X) :=
  have := E.epi_map_ambientπ_of_retraction n r hr
  E.inl_isoBiprodOfHomologyRetraction_inv n _ _

/-- The splitting is natural in maps of pairs that commute with the retractions. -/
@[reassoc]
theorem isoBiprodOfRetraction_hom_naturality {Y : CWPair.{u}}
    [HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj Y)) ((E.E n).obj Y)]
    (r' : CWPair.ambient.obj Y ⟶ CWPair.subspace.obj Y)
    (hr' : CWPair.subspaceι.app Y ≫ r' = 𝟙 _) (f : X ⟶ Y)
    (hf : CWPair.ambient.map f ≫ r' = r ≫ CWPair.subspace.map f) :
    (E.E n).map (CWPair.ambient.map f) ≫ (E.isoBiprodOfRetraction n r' hr').hom =
      (E.isoBiprodOfRetraction n r hr).hom ≫
        biprod.map ((E.E n).map (CWPair.subspace.map f)) ((E.E n).map f) :=
  have := E.epi_map_ambientπ_of_retraction n r hr
  have := E.epi_map_ambientπ_of_retraction n r' hr'
  E.isoBiprodOfHomologyRetraction_hom_naturality n _ _ _ _ f <| by
    simp only [← Functor.map_comp, hf]

end Retraction

/-! ### The split augmentation -/

section Augmentation

variable [Balanced C]

/-- The biproduct in the splitting of the pair `(X, *)` exists, since its subspace is `point`. -/
private instance hasBinaryBiproduct_subspace_pointed
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [h : HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))] :
    HasBinaryBiproduct ((E.E n).obj (CWPair.subspace.obj (CWPair.pointed.obj X)))
      ((E.E n).obj (CWPair.pointed.obj X)) := h

/-- **The split augmentation** `Eₙ(X) ≅ Eₙ(*) ⊞ Eₙ(X, *)` of a pointed CW complex `X`: the
splitting of the pair `(X, *)` given by the retraction `X ⟶ *`. The projections are induced by
`X ⟶ *` and `(X, ∅) ⟶ (X, *)`. The subspace of `(X, *)` is `CWPair.point` by definition. -/
def augmentationIso (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))] :
    (E.E n).obj (CWPair.ambient.obj (CWPair.pointed.obj X)) ≅
      (E.E n).obj CWPair.point ⊞ (E.E n).obj (CWPair.pointed.obj X) :=
  E.isoBiprodOfRetraction n (X := CWPair.pointed.obj X) (CWPair.ambientToPoint _)
    (by rw [CWPair.subspaceι_app_pointed]; exact CWPair.basepointι_comp_ambientToPoint X)

@[reassoc (attr := simp)]
lemma augmentationIso_hom_fst (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))] :
    (E.augmentationIso n X).hom ≫ biprod.fst =
      (E.E n).map (CWPair.ambientToPoint (CWPair.pointed.obj X)) :=
  E.isoBiprodOfRetraction_hom_fst n (X := CWPair.pointed.obj X) _ _

@[reassoc (attr := simp)]
lemma augmentationIso_hom_snd (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))] :
    (E.augmentationIso n X).hom ≫ biprod.snd =
      (E.E n).map (CWPair.ambientπ.app (CWPair.pointed.obj X)) :=
  E.isoBiprodOfRetraction_hom_snd n (X := CWPair.pointed.obj X) _ _

/-- The inclusion of the first summand is induced by the inclusion of the basepoint. -/
@[reassoc (attr := simp)]
lemma inl_augmentationIso_inv (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))] :
    biprod.inl ≫ (E.augmentationIso n X).inv = (E.E n).map (CWPair.basepointι X) := by
  rw [← CWPair.subspaceι_app_pointed]
  exact E.inl_isoBiprodOfRetraction_inv n (X := CWPair.pointed.obj X) _ _

/-- The splitting is natural in based maps. -/
@[reassoc]
theorem augmentationIso_hom_naturality
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj X))]
    [HasBinaryBiproduct ((E.E n).obj CWPair.point) ((E.E n).obj (CWPair.pointed.obj Y))]
    (f : X ⟶ Y) :
    (E.E n).map (CWPair.ambient.map (CWPair.pointed.map f)) ≫ (E.augmentationIso n Y).hom =
      (E.augmentationIso n X).hom ≫ biprod.map (𝟙 _) ((E.E n).map (CWPair.pointed.map f)) := by
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, augmentationIso_hom_fst, biprod.map_fst, Category.comp_id,
      ← Functor.map_comp, CWPair.ambient_map_comp_ambientToPoint]
  · simp only [Category.assoc, augmentationIso_hom_snd, biprod.map_snd,
      augmentationIso_hom_snd_assoc, ← Functor.map_comp, CWPair.ambientπ.naturality,
      Functor.id_map]

end Augmentation

end UnreducedHomologyTheory

end TauCeti
