/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Accessible
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument

/-!
# Cofibrantly generated and accessible model categories

A cofibrantly generated model category has two visible small classes of morphisms, each admitting
the small object argument, which generate its cofibrations and trivial cofibrations. It is
combinatorial when its underlying category is locally presentable. The generating classes and all
four hypotheses on them are retained in `CofibrantlyGeneratedData`.

An accessible model category is locally presentable and has accessible functorial factorizations for
both of its weak factorization systems. A combinatorial model category is accessible: the two
generating classes give the two required accessible weak factorization systems.

## Main definitions and results

* `HomotopicalAlgebra.CofibrantlyGeneratedData` and `HomotopicalAlgebra.IsCofibrantlyGenerated`.
* `HomotopicalAlgebra.CombinatorialData` and `HomotopicalAlgebra.IsCombinatorial`.
* `HomotopicalAlgebra.IsAccessibleModel`, with its two existential factorization fields.
* `HomotopicalAlgebra.isAccessibleModel_of_isCombinatorial`.
* `HomotopicalAlgebra.isomorphismsTopCombinatorialData`, the generating data with empty classes for
  the model structure whose two weak factorization systems are `(isomorphisms, ⊤)`.

## References

* M. Hovey, *Model categories*, Definition 2.1.17.
* J. Lurie, *Higher Topos Theory*, Definition A.2.6.1.
* HKRS, Definition 3.1.6 and Corollary 3.1.7.
* J. Rosický, *On combinatorial model categories*, Definition 5.1.
-/

public section

open CategoryTheory Limits
open CategoryTheory.MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Every morphism has the right lifting property with respect to the empty class. -/
@[simp]
lemma bot_rlp : (⊥ : MorphismProperty C).rlp = ⊤ := by
  ext X Y f
  constructor
  · intro _
    exact top_apply f
  · intro _ X Y g hg
    exact hg.elim

/-- The double orthogonal of the empty class is the class of isomorphisms. -/
lemma bot_rlp_llp : (⊥ : MorphismProperty C).rlp.llp = isomorphisms C := by
  rw [bot_rlp]
  let _ : IsWeakFactorizationSystem (isomorphisms C) ⊤ :=
    isWeakFactorizationSystem_isomorphisms_top
  exact llp_eq_of_wfs _ _

/-- The empty class of morphisms is small at every universe. -/
lemma isSmall_bot : IsSmall.{w} (⊥ : MorphismProperty C) := by
  rw [isSmall_iff_eq_ofHoms]
  refine ⟨ULift.{w} Empty, fun e ↦ e.down.elim, fun e ↦ e.down.elim,
    fun e ↦ e.down.elim, (eq_bot_iff.mpr ?_).symm⟩
  rintro X Y f ⟨e, _⟩

/-- The empty class admits the small object argument on a locally presentable category. -/
lemma hasSmallObjectArgument_bot [IsLocallyPresentable.{w} C] :
    HasSmallObjectArgument.{w} (⊥ : MorphismProperty C) := by
  let _ : IsSmall.{w} (⊥ : MorphismProperty C) := isSmall_bot
  exact hasSmallObjectArgument_of_isLocallyPresentable _

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Explicit generating data for a model category. The fields `I` and `J` remain visible, together
with their smallness, their small object arguments, and the two class equalities. -/
structure CofibrantlyGeneratedData (C : Type u) [Category.{v} C] [ModelCategory C] :
    Type (max u v) where
  /-- The small class generating the cofibrations. -/
  I : MorphismProperty C
  /-- The small class generating the trivial cofibrations. -/
  J : MorphismProperty C
  isSmallI : I.IsSmall.{w}
  isSmallJ : J.IsSmall.{w}
  hasSmallObjectArgumentI : HasSmallObjectArgument.{w} I
  hasSmallObjectArgumentJ : HasSmallObjectArgument.{w} J
  cofibrations_eq : cofibrations C = I.rlp.llp
  trivialCofibrations_eq : trivialCofibrations C = J.rlp.llp

/-- A model category is cofibrantly generated when it has explicit generating data. This is a
quantified predicate, not an unquantified typeclass synonym. -/
@[expose]
def IsCofibrantlyGenerated (C : Type u) [Category.{v} C] [ModelCategory C] : Prop :=
  Nonempty (CofibrantlyGeneratedData.{w} C)

/-- Introduce cofibrant generation from its named data. -/
theorem IsCofibrantlyGenerated.intro (d : CofibrantlyGeneratedData.{w} C) :
    IsCofibrantlyGenerated.{w} C := ⟨d⟩

/-- Eliminate cofibrant generation to a proposition using its named data. -/
theorem IsCofibrantlyGenerated.elim {p : Prop} (h : IsCofibrantlyGenerated.{w} C)
    (hd : CofibrantlyGeneratedData.{w} C → p) : p := by
  obtain ⟨d⟩ := h
  exact hd d

/-- A combinatorial model category has cofibrant-generation data and a locally presentable
underlying category. -/
structure CombinatorialData (C : Type u) [Category.{v} C] [ModelCategory C]
    extends CofibrantlyGeneratedData.{w} C where
  isLocallyPresentable : IsLocallyPresentable.{w} C

/-- A model category is combinatorial when it has named combinatorial data. -/
@[expose]
def IsCombinatorial (C : Type u) [Category.{v} C] [ModelCategory C] : Prop :=
  Nonempty (CombinatorialData.{w} C)

/-- Introduce combinatoriality from its named data. -/
theorem IsCombinatorial.intro (d : CombinatorialData.{w} C) : IsCombinatorial.{w} C := ⟨d⟩

/-- Eliminate combinatoriality to a proposition using its named data. -/
theorem IsCombinatorial.elim {p : Prop} (h : IsCombinatorial.{w} C)
    (hd : CombinatorialData.{w} C → p) : p := by
  obtain ⟨d⟩ := h
  exact hd d

/-- A combinatorial model category is cofibrantly generated. -/
theorem IsCombinatorial.isCofibrantlyGenerated (h : IsCombinatorial.{w} C) :
    IsCofibrantlyGenerated.{w} C :=
  h.elim fun d ↦ ⟨d.toCofibrantlyGeneratedData⟩

/-- The underlying category of a combinatorial model category is locally presentable. -/
theorem IsCombinatorial.isLocallyPresentable (h : IsCombinatorial.{w} C) :
    IsLocallyPresentable.{w} C :=
  h.elim fun d ↦ d.isLocallyPresentable

/-- An accessible model category is locally presentable and has an accessible functorial
factorization for each of its two weak factorization systems. -/
class IsAccessibleModel (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  isLocallyPresentable : IsLocallyPresentable.{w} C
  exists_cofibrations :
    ∃ fd : FunctorialFactorizationData (cofibrations C) (trivialFibrations C),
      fd.Z.IsAccessible.{w}
  exists_trivialCofibrations :
    ∃ fd : FunctorialFactorizationData (trivialCofibrations C) (fibrations C),
      fd.Z.IsAccessible.{w}

/-- The cofibration/trivial-fibration weak factorization system of an accessible model category is
accessible. -/
lemma IsAccessibleModel.isAccessibleWFS_cofibrations (h : IsAccessibleModel.{w} C) :
    IsAccessibleWFS.{w} (cofibrations C) (trivialFibrations C) :=
  IsAccessibleWFS.mk h.isLocallyPresentable inferInstance
    h.exists_cofibrations

/-- The trivial-cofibration/fibration weak factorization system of an accessible model category is
accessible. -/
lemma IsAccessibleModel.isAccessibleWFS_trivialCofibrations (h : IsAccessibleModel.{w} C) :
    IsAccessibleWFS.{w} (trivialCofibrations C) (fibrations C) :=
  IsAccessibleWFS.mk h.isLocallyPresentable inferInstance
    h.exists_trivialCofibrations

namespace CofibrantlyGeneratedData

/-- The first generated weak factorization system is accessible. -/
lemma isAccessibleWFS_cofibrations (d : CofibrantlyGeneratedData.{w} C)
    [IsLocallyPresentable.{w} C] :
    IsAccessibleWFS.{w} (cofibrations C) (trivialFibrations C) := by
  let _ : d.I.IsSmall.{w} := d.isSmallI
  rw [← cofibrations_rlp C, d.cofibrations_eq, rlp_llp_rlp]
  exact isAccessibleWFS_of_isSmall d.I

/-- The second generated weak factorization system is accessible. -/
lemma isAccessibleWFS_trivialCofibrations (d : CofibrantlyGeneratedData.{w} C)
    [IsLocallyPresentable.{w} C] :
    IsAccessibleWFS.{w} (trivialCofibrations C) (fibrations C) := by
  let _ : d.J.IsSmall.{w} := d.isSmallJ
  rw [← trivialCofibrations_rlp C, d.trivialCofibrations_eq, rlp_llp_rlp]
  exact isAccessibleWFS_of_isSmall d.J

end CofibrantlyGeneratedData

namespace CombinatorialData

/-- Accessibility of the cofibration/trivial-fibration system from named combinatorial data. -/
lemma isAccessibleWFS_cofibrations (d : CombinatorialData.{w} C) :
    IsAccessibleWFS.{w} (cofibrations C) (trivialFibrations C) := by
  let _ : IsLocallyPresentable.{w} C := d.isLocallyPresentable
  exact d.toCofibrantlyGeneratedData.isAccessibleWFS_cofibrations

/-- Accessibility of the trivial-cofibration/fibration system from named combinatorial data. -/
lemma isAccessibleWFS_trivialCofibrations (d : CombinatorialData.{w} C) :
    IsAccessibleWFS.{w} (trivialCofibrations C) (fibrations C) := by
  let _ : IsLocallyPresentable.{w} C := d.isLocallyPresentable
  exact d.toCofibrantlyGeneratedData.isAccessibleWFS_trivialCofibrations

/-- Named combinatorial data induces the canonical accessible-model structure. -/
theorem isAccessibleModel (d : CombinatorialData.{w} C) : IsAccessibleModel.{w} C where
  isLocallyPresentable := d.isLocallyPresentable
  exists_cofibrations :=
    d.isAccessibleWFS_cofibrations.exists_functorialFactorizationData
  exists_trivialCofibrations :=
    d.isAccessibleWFS_trivialCofibrations.exists_functorialFactorizationData

end CombinatorialData

/-- Every combinatorial model category is accessible. -/
theorem isAccessibleModel_of_isCombinatorial (h : IsCombinatorial.{w} C) :
    IsAccessibleModel.{w} C :=
  h.elim fun d ↦ d.isAccessibleModel

/-- The model structure with all morphisms as weak equivalences and fibrations, and isomorphisms as
cofibrations. Both weak factorization systems are `(isomorphisms, ⊤)`. -/
@[expose, instance_reducible]
def isomorphismsTopModelCategory (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C] : ModelCategory C := by
  let _ : CategoryWithWeakEquivalences C := ⟨⊤⟩
  let _ : CategoryWithCofibrations C := ⟨isomorphisms C⟩
  let _ : CategoryWithFibrations C := ⟨⊤⟩
  let _ : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem (isomorphisms C) ((⊤ : MorphismProperty C) ⊓ ⊤)
    simpa only [inf_idem] using isWeakFactorizationSystem_isomorphisms_top (C := C)
  let _ : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    change IsWeakFactorizationSystem ((isomorphisms C) ⊓ ⊤) (⊤ : MorphismProperty C)
    simpa only [inf_top_eq] using isWeakFactorizationSystem_isomorphisms_top (C := C)
  let _ : (weakEquivalences C).HasTwoOutOfThreeProperty := by
    change (⊤ : MorphismProperty C).HasTwoOutOfThreeProperty
    infer_instance
  exact ModelCategory.mk' C

/-- Empty generating classes give combinatorial data for `isomorphismsTopModelCategory` on every
locally presentable category with finite limits and colimits. -/
@[expose, instance_reducible]
def isomorphismsTopCombinatorialData (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C] [IsLocallyPresentable.{w} C] :
    @CombinatorialData.{w} C _ (isomorphismsTopModelCategory C) := by
  let _ : ModelCategory C := isomorphismsTopModelCategory C
  exact
    { I := ⊥
      J := ⊥
      isSmallI := isSmall_bot
      isSmallJ := isSmall_bot
      hasSmallObjectArgumentI := hasSmallObjectArgument_bot
      hasSmallObjectArgumentJ := hasSmallObjectArgument_bot
      cofibrations_eq := (bot_rlp_llp (C := C)).symm
      trivialCofibrations_eq := by
        have h : (isomorphisms C) ⊓ (⊤ : MorphismProperty C) =
            (⊥ : MorphismProperty C).rlp.llp := by
          rw [inf_top_eq]
          exact bot_rlp_llp.symm
        exact h
      isLocallyPresentable := inferInstance }

end HomotopicalAlgebra
