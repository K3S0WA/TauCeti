/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleFactorization

/-!
# Ordinary-import checks for accessible factorization

The identity-left factorization on `Type w` has source projection as its middle-object functor.
This consumer checks accessibility of both factor endofunctors and both replacements, and computes
all four constructions on a closed nonidentity arrow between types.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.AccessibleFactorizationConsumer

universe w

/-- A closed nonidentity arrow in `Type w`, used for the identity-left computation checks. -/
@[expose]
def boolUnitArrow : Arrow (Type w) :=
  Arrow.mk (↾fun _ : ULift.{w} Bool ↦ (PUnit.unit : PUnit.{w+1}))

/-- The first factor of the identity-left factorization on types is accessible. -/
theorem type_lFun_isAccessible :
    (isomorphismsTopFactorizationData (C := Type w)).lFun.IsAccessible.{w} := by
  let _ : (isomorphismsTopFactorizationData (C := Type w)).Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact (isomorphismsTopFactorizationData (C := Type w)).lFun_isAccessible

/-- The second factor of the identity-left factorization on types is accessible. -/
theorem type_rFun_isAccessible :
    (isomorphismsTopFactorizationData (C := Type w)).rFun.IsAccessible.{w} := by
  let _ : (isomorphismsTopFactorizationData (C := Type w)).Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact (isomorphismsTopFactorizationData (C := Type w)).rFun_isAccessible

/-- Cofibrant replacement for the identity-left factorization on types is accessible. -/
theorem type_cofibrantReplacement_isAccessible :
    (isomorphismsTopFactorizationData (C := Type w)).cofibrantReplacement.IsAccessible.{w} := by
  let _ : (isomorphismsTopFactorizationData (C := Type w)).Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact (isomorphismsTopFactorizationData (C := Type w)).cofibrantReplacement_isAccessible

/-- Fibrant replacement for the identity-left factorization on types is accessible. -/
theorem type_fibrantReplacement_isAccessible :
    (isomorphismsTopFactorizationData (C := Type w)).fibrantReplacement.IsAccessible.{w} := by
  let _ : (isomorphismsTopFactorizationData (C := Type w)).Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact (isomorphismsTopFactorizationData (C := Type w)).fibrantReplacement_isAccessible

/-- The identity-left middle-object functor on types is literally source projection. -/
theorem type_identityLeft_Z :
    (isomorphismsTopFactorizationData (C := Type w)).Z = Arrow.leftFunc :=
  isomorphismsTopFactorizationData_Z

/-- The first identity-left factor of the closed arrow is the identity on its source. -/
@[simp]
theorem boolUnitArrow_lFun :
    ((isomorphismsTopFactorizationData (C := Type w)).lFun.obj boolUnitArrow) =
      CategoryTheory.Arrow.mk (𝟙 (ULift.{w} Bool)) := rfl

/-- The second identity-left factor of the closed arrow is the original arrow. -/
@[simp]
theorem boolUnitArrow_rFun :
    ((isomorphismsTopFactorizationData (C := Type w)).rFun.obj boolUnitArrow) =
      boolUnitArrow := rfl

/-- Identity-left cofibrant replacement computes to the initial type. -/
@[simp]
theorem type_cofibrantReplacement_obj :
    (isomorphismsTopFactorizationData (C := Type w)).cofibrantReplacement.obj
      (ULift.{w} Bool) = (⊥_ Type w) := rfl

/-- Identity-left fibrant replacement computes to the original type. -/
@[simp]
theorem type_fibrantReplacement_obj :
    (isomorphismsTopFactorizationData (C := Type w)).fibrantReplacement.obj
      (ULift.{w} Bool) = (ULift.{w} Bool) := rfl

/-- The comparison from identity-left cofibrant replacement is the initial map. -/
@[simp]
theorem type_cofibrantReplacement_p :
    (isomorphismsTopFactorizationData (C := Type w)).p.app
      ((Arrow.initialMap (C := Type w)).obj (ULift.{w} Bool)) =
        initial.to (ULift.{w} Bool) := rfl

/-- The comparison to identity-left fibrant replacement is the terminal map. -/
@[simp]
theorem type_fibrantReplacement_i :
    (isomorphismsTopFactorizationData (C := Type w)).i.app
      ((Arrow.terminalMap (C := Type w)).obj (ULift.{w} Bool)) =
        𝟙 (ULift.{w} Bool) := rfl

#check @CategoryTheory.Arrow.ofNatTrans_isAccessible
#check @CategoryTheory.MorphismProperty.FunctorialFactorizationData.lFun_isAccessible
#check @CategoryTheory.MorphismProperty.FunctorialFactorizationData.rFun_isAccessible
#check @FunctorialFactorizationData.cofibrantReplacement_isAccessible
#check @FunctorialFactorizationData.fibrantReplacement_isAccessible
#check @IsAccessibleModel.exists_cofibrations_accessibleFactorization
#check @IsAccessibleModel.exists_trivialCofibrations_accessibleFactorization
#check @type_lFun_isAccessible
#check @type_rFun_isAccessible
#check @type_cofibrantReplacement_isAccessible
#check @type_fibrantReplacement_isAccessible
#check @type_identityLeft_Z
#check @boolUnitArrow_lFun
#check @boolUnitArrow_rFun

#print axioms CategoryTheory.Arrow.ofNatTrans_isAccessible
#print axioms CategoryTheory.MorphismProperty.FunctorialFactorizationData.lFun_isAccessible
#print axioms CategoryTheory.MorphismProperty.FunctorialFactorizationData.rFun_isAccessible
#print axioms FunctorialFactorizationData.cofibrantReplacement_isAccessible
#print axioms FunctorialFactorizationData.fibrantReplacement_isAccessible
#print axioms IsAccessibleModel.exists_cofibrations_accessibleFactorization
#print axioms IsAccessibleModel.exists_trivialCofibrations_accessibleFactorization
#print axioms type_lFun_isAccessible
#print axioms type_rFun_isAccessible
#print axioms type_cofibrantReplacement_isAccessible
#print axioms type_fibrantReplacement_isAccessible

end HomotopicalAlgebra.AccessibleFactorizationConsumer
