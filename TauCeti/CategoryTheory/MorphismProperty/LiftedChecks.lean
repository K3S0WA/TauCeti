/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Lifted
public import TauCeti.CategoryTheory.MorphismProperty.Accessible

/-!
# Concrete checks for left-lifted morphism classes

The identity adjunction on `Type 0` lifts the isomorphism/top weak factorization system to
itself. The identity on `Bool` belongs to the lifted left class, whereas the nonidentity map
from `Bool` to `PUnit` does not.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory

/-- The nonidentity map from `Bool` to `PUnit` is not in the left class lifted along the
identity functor on `Type 0`. -/
theorem boolUnit_not_leftLifted :
    ¬ leftLifted (isomorphisms (Type 0)) (𝟭 (Type 0))
      AccessibleWFSChecks.boolUnitArrow.hom := by
  intro hf
  -- The membership equivalence turns the lifted hypothesis into an isomorphism structure.
  let _ : IsIso AccessibleWFSChecks.boolUnitArrow.hom := (leftLifted_iff _ _ _).1 hf
  have h := IsIso.hom_inv_id AccessibleWFSChecks.boolUnitArrow.hom
  have hfalse := congrArg (fun k : Bool ⟶ Bool ↦ k false) h
  have htrue := congrArg (fun k : Bool ⟶ Bool ↦ k true) h
  -- Evaluating at both booleans gives the same element but different identity values.
  simp only [types_comp_apply, AccessibleWFSChecks.boolUnitArrow,
    Arrow.mk_hom, TypeCat.ofHom_apply] at hfalse htrue
  exact Bool.noConfusion (hfalse.symm.trans htrue)

/-- The identity on `Bool` is in the left class lifted along the identity functor. -/
theorem boolIdentity_leftLifted :
    leftLifted (isomorphisms (Type 0)) (𝟭 (Type 0)) (𝟙 Bool) := by
  apply (leftLifted_iff _ _ _).2
  -- Under the identity functor, lifted membership is the usual isomorphism type class.
  change IsIso (𝟙 Bool)
  infer_instance

/-- The explicit identity adjunction gives the map-class form of adjunction transposition. -/
theorem typeIdentity_llp_map (T : MorphismProperty (Type 0)) :
    (T.map (𝟭 (Type 0))).llp = T.llp.inverseImage (𝟭 (Type 0)) :=
  Adjunction.id.llp_map T

/-- The identity-adjunction specialization of the exact lifted-class equality. -/
theorem typeIdentity_leftLifted_llp_rlp :
    ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0))).rlp.llp =
      (isomorphisms (Type 0)).inverseImage (𝟭 (Type 0)) := by
  let _ : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
    isWeakFactorizationSystem_isomorphisms_top
  exact leftLifted_llp_rlp (isomorphisms (Type 0)) ⊤ (𝟭 (Type 0))

/-- The identity-left factorization, with its second factor shown to lie in the lifted right
class. -/
@[expose]
def typeIdentityLeftLiftedFactorizationData :
    FactorizationData ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0)))
      ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0))).rlp := by
  let _ : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
    isWeakFactorizationSystem_isomorphisms_top
  intro X Y f
  let d := isomorphismsTopFactorizationData.factorizationData f
  exact
    { Z := d.Z
      i := d.i
      p := d.p
      fac := d.fac
      hi := d.hi
      hp := by
        -- The existing WFS identifies the right class, while the original data gives `⊤`.
        rw [inverseImage_id, rlp_eq_of_wfs (isomorphisms (Type 0)) ⊤]
        exact d.hp }

/-- The concrete lifted factorization has the identity as its first factor. -/
@[simp]
lemma typeIdentityLeftLiftedFactorizationData_i :
    (typeIdentityLeftLiftedFactorizationData AccessibleWFSChecks.boolUnitArrow.hom).i =
      𝟙 Bool :=
  rfl

/-- The concrete lifted factorization has the original map as its second factor. -/
@[simp]
lemma typeIdentityLeftLiftedFactorizationData_p :
    (typeIdentityLeftLiftedFactorizationData AccessibleWFSChecks.boolUnitArrow.hom).p =
      AccessibleWFSChecks.boolUnitArrow.hom :=
  rfl

/-- Factorizations for the pair lifted along the identity adjunction on `Type 0`. -/
theorem typeIdentityLeftLiftedHasFactorization :
    HasFactorization ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0)))
      ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0))).rlp :=
  ⟨fun f ↦ ⟨typeIdentityLeftLiftedFactorizationData f⟩⟩

/-- The lifted identity pair on `Type 0` is a weak factorization system. -/
theorem isWeakFactorizationSystem_typeIdentity_leftLifted :
    IsWeakFactorizationSystem ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0)))
      ((isomorphisms (Type 0)).inverseImage (𝟭 (Type 0))).rlp := by
  let _ : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
    isWeakFactorizationSystem_isomorphisms_top
  let _ := typeIdentityLeftLiftedHasFactorization
  exact isWeakFactorizationSystem_leftLifted (isomorphisms (Type 0)) ⊤ (𝟭 (Type 0))

end CategoryTheory.MorphismProperty
