/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleFactorization

/-!
# Ordinary-import checks for accessible factorization

This consumer checks both factor accessibility results and both replacement accessibility results
on `Type w`. It also computes the identity-left factorization of an explicit arrow and its first
and second factor endofunctors.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.AccessibleFactorizationConsumer

universe w

section GeneralType

variable [ModelCategory (Type w)]
variable (F : (cofibrations (Type w)).FunctorialFactorizationData
  (trivialFibrations (Type w))) [F.Z.IsAccessible.{w}]
variable (G : (trivialCofibrations (Type w)).FunctorialFactorizationData
  (fibrations (Type w))) [G.Z.IsAccessible.{w}]

/-- The first factor of the cofibration/trivial-fibration factorization is accessible. -/
theorem type_firstFactor_isAccessible : (F.lFun).IsAccessible.{w} :=
  F.lFun_isAccessible

/-- The second factor of the cofibration/trivial-fibration factorization is accessible. -/
theorem type_secondFactor_isAccessible : (F.rFun).IsAccessible.{w} :=
  F.rFun_isAccessible

/-- Cofibrant replacement on `Type w` is accessible. -/
theorem type_cofibrantReplacement_isAccessible :
    (F.cofibrantReplacement).IsAccessible.{w} :=
  F.cofibrantReplacement_isAccessible

/-- Fibrant replacement on `Type w` is accessible. -/
theorem type_fibrantReplacement_isAccessible :
    (G.fibrantReplacement).IsAccessible.{w} :=
  G.fibrantReplacement_isAccessible

omit [F.Z.IsAccessible.{w}] in
/-- The cofibrant-replacement counit is a trivial fibration. -/
theorem type_cofibrantReplacementCounit_trivialFibration (X : Type w) :
    trivialFibrations (Type w) ((F.cofibrantReplacementCounit).app X) :=
  F.cofibrantReplacementCounit_app_trivialFibration X

omit [G.Z.IsAccessible.{w}] in
/-- The fibrant-replacement unit is a trivial cofibration. -/
theorem type_fibrantReplacementUnit_trivialCofibration (X : Type w) :
    trivialCofibrations (Type w) ((G.fibrantReplacementUnit).app X) :=
  G.fibrantReplacementUnit_app_trivialCofibration X

end GeneralType

section CanonicalModel

variable [ModelCategory (Type w)]

/-- The canonical accessible-model package gives both factors and cofibrant replacement. -/
theorem type_exists_cofibrationFactorization_accessible
    (h : IsAccessibleModel.{w} (Type w)) :
    ∃ F : (cofibrations (Type w)).FunctorialFactorizationData
      (trivialFibrations (Type w)), F.lFun.IsAccessible.{w} ∧ F.rFun.IsAccessible.{w} ∧
        F.cofibrantReplacement.IsAccessible.{w} :=
  h.exists_cofibrationFactorization_accessible

/-- The canonical accessible-model package gives both factors and fibrant replacement. -/
theorem type_exists_trivialCofibrationFactorization_accessible
    (h : IsAccessibleModel.{w} (Type w)) :
    ∃ F : (trivialCofibrations (Type w)).FunctorialFactorizationData
      (fibrations (Type w)), F.lFun.IsAccessible.{w} ∧ F.rFun.IsAccessible.{w} ∧
        F.fibrantReplacement.IsAccessible.{w} :=
  h.exists_trivialCofibrationFactorization_accessible

end CanonicalModel

/-- The identity-left factorization data on `Type w`. -/
@[expose]
def identityLeftData : FunctorialFactorizationData (isomorphisms (Type w)) ⊤ :=
  isomorphismsTopFactorizationData

/-- An explicit nonidentity arrow in `Type w`. -/
@[expose]
def boolUnitArrow : Arrow (Type w) :=
  Arrow.mk (↾fun _ : ULift.{w} Bool ↦ PUnit.unit)

/-- The identity-left factorization of `boolUnitArrow`. -/
@[expose]
def boolUnitFactorization := identityLeftData.factorizationData boolUnitArrow.hom

/-- The identity-left middle-object functor is definitionally the source projection. -/
@[simp] lemma identityLeftData_Z :
    identityLeftData.{w}.Z = (Arrow.leftFunc : Arrow (Type w) ⥤ Type w) := rfl

/-- The explicit factorization has the source type as its middle object. -/
@[simp] lemma boolUnitFactorization_middle :
    boolUnitFactorization.{w}.Z = ULift.{w} Bool := rfl

/-- The explicit first factor is the identity. -/
@[simp] lemma boolUnitFactorization_i :
    boolUnitFactorization.{w}.i = 𝟙 (ULift.{w} Bool) := rfl

/-- The explicit second factor is the original map. -/
@[simp] lemma boolUnitFactorization_p :
    boolUnitFactorization.{w}.p = boolUnitArrow.hom := rfl

/-- The explicit factors compose to the original map. -/
lemma boolUnitFactorization_fac :
    boolUnitFactorization.{w}.i ≫ boolUnitFactorization.p = boolUnitArrow.hom :=
  boolUnitFactorization.fac

/-- The first factor of the identity-left factorization is the identity arrow. -/
@[simp] lemma identityLeft_lFun_obj_hom (f : Arrow (Type w)) :
    ((identityLeftData.{w}.lFun).obj f).hom = 𝟙 f.left := rfl

/-- The second factor of the identity-left factorization is the original arrow. -/
@[simp] lemma identityLeft_rFun_obj (f : Arrow (Type w)) :
    (identityLeftData.{w}.rFun).obj f = f := by
  exact Arrow.mk_eq f

/-- The identity-left first-factor endofunctor on `Type w` is accessible. -/
theorem identityLeft_lFun_isAccessible : (identityLeftData.{w}.lFun).IsAccessible.{w} := by
  let _ : identityLeftData.{w}.Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact identityLeftData.lFun_isAccessible

/-- The identity-left second-factor endofunctor on `Type w` is accessible. -/
theorem identityLeft_rFun_isAccessible : (identityLeftData.{w}.rFun).IsAccessible.{w} := by
  let _ : identityLeftData.{w}.Z.IsAccessible.{w} :=
    isomorphismsTopFactorizationData_Z_isAccessible
  exact identityLeftData.rFun_isAccessible

#check @type_firstFactor_isAccessible
#check @type_secondFactor_isAccessible
#check @type_cofibrantReplacement_isAccessible
#check @type_fibrantReplacement_isAccessible
#check @type_exists_cofibrationFactorization_accessible
#check @type_exists_trivialCofibrationFactorization_accessible
#check @identityLeftData_Z
#check @boolUnitFactorization_middle
#check @boolUnitFactorization_i
#check @boolUnitFactorization_p
#check @identityLeft_lFun_obj_hom
#check @identityLeft_rFun_obj

#print axioms type_firstFactor_isAccessible
#print axioms type_secondFactor_isAccessible
#print axioms type_cofibrantReplacement_isAccessible
#print axioms type_fibrantReplacement_isAccessible
#print axioms type_exists_cofibrationFactorization_accessible
#print axioms type_exists_trivialCofibrationFactorization_accessible
#print axioms type_cofibrantReplacementCounit_trivialFibration
#print axioms type_fibrantReplacementUnit_trivialCofibration
#print axioms boolUnitFactorization_fac
#print axioms identityLeft_lFun_isAccessible
#print axioms identityLeft_rFun_isAccessible

end HomotopicalAlgebra.AccessibleFactorizationConsumer
