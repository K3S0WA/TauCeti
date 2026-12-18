/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.RightLifted
public import TauCeti.CategoryTheory.MorphismProperty.Accessible

/-!
# Checks for right-lifted morphism classes

For the identity adjunction on types, the right-lifted pair associated to all morphisms has
left class the isomorphisms. The `Bool ⟶ PUnit` map belongs to the right class but not to
the left class, rejecting it as a left-lifted map.
-/

public section

namespace CategoryTheory.MorphismProperty.RightLiftedChecks

open CategoryTheory

universe v v' u u'

section Generic

variable {C : Type u} [Category.{v} C] {K : Type u'} [Category.{v'} K]

/-- The exact generic right-lifted class identity, replayed through the ordinary import. -/
example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    (U : K ⥤ C) [U.IsRightAdjoint] :
    (R.inverseImage U).llp.rlp = R.inverseImage U :=
  rightLifted_llp_rlp L R U

/-- The exact generic WFS consequence, with no factorization premise for any other pair. -/
example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    (U : K ⥤ C) [U.IsRightAdjoint]
    [HasFactorization (R.inverseImage U).llp (R.inverseImage U)] :
    IsWeakFactorizationSystem (R.inverseImage U).llp (R.inverseImage U) :=
  isWeakFactorizationSystem_rightLifted L R U

/-- The explicit-adjunction form has no chosen adjoint in its interface. -/
example (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    {V : C ⥤ K} {U : K ⥤ C} (adj : V ⊣ U) :
    (R.inverseImage U).llp.rlp = R.inverseImage U :=
  rightLifted_llp_rlp_of_adjunction L R adj

end Generic

section TypeIdentity

/-- The nonidentity function from `Bool` to `PUnit`. -/
@[expose]
def boolUnit : Bool ⟶ PUnit :=
  ↾fun _ ↦ PUnit.unit

/-- The right-lifted pair for `⊤` along the identity functor on `Type 0`. -/
@[expose]
def typePair : MorphismProperty (Type 0) × MorphismProperty (Type 0) :=
  rightLiftedPair (⊤ : MorphismProperty (Type 0)) (𝟭 _)

local instance typeWFS : IsWeakFactorizationSystem (isomorphisms (Type 0)) ⊤ :=
  isWeakFactorizationSystem_isomorphisms_top

local instance typeIdRightAdjoint : (𝟭 (Type 0)).IsRightAdjoint where
  exists_leftAdjoint := ⟨𝟭 _, ⟨Adjunction.id⟩⟩

/-- The identity-right-adjoint class identity specializes to `Type 0`. -/
theorem type_rightLifted_llp_rlp :
    (((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)).llp.rlp) =
      (⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _) :=
  rightLifted_llp_rlp (isomorphisms (Type 0)) ⊤ (𝟭 _)

/-- The exact lifted pair on `Type 0` has the required factorizations, transported here only
through the definitional identity inverse image and the WFS identity `⊤.llp = isomorphisms`. -/
local instance typePairHasFactorization :
    HasFactorization ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)).llp
      ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)) := by
  simpa only [inverseImage_id, llp_eq_of_wfs (isomorphisms (Type 0)) ⊤] using
    (inferInstance : HasFactorization (isomorphisms (Type 0)) (⊤ : MorphismProperty (Type 0)))

/-- The named right-lifted WFS construction applies to this concrete pair. -/
theorem type_isWeakFactorizationSystem_rightLifted :
    IsWeakFactorizationSystem ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)).llp
      ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)) :=
  isWeakFactorizationSystem_rightLifted (isomorphisms (Type 0)) ⊤ (𝟭 _)

/-- The first projection of the named concrete pair is `⊤.llp`. -/
theorem typePair_fst : typePair.1 = (⊤ : MorphismProperty (Type 0)).llp := by
  change ((⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _)).llp =
    (⊤ : MorphismProperty (Type 0)).llp
  rw [inverseImage_id]

/-- The second projection of the named concrete pair is `⊤`. -/
theorem typePair_snd : typePair.2 = (⊤ : MorphismProperty (Type 0)) := by
  change (⊤ : MorphismProperty (Type 0)).inverseImage (𝟭 _) = ⊤
  rw [inverseImage_id]

/-- The nonidentity map belongs to the concrete right-lifted right class. -/
theorem boolUnit_mem_right : rightLifted (⊤ : MorphismProperty (Type 0)) (𝟭 _) boolUnit :=
  top_apply _

/-- The nonidentity map does not belong to the concrete pair's left class: that class is exactly
the isomorphisms, while this map identifies `false` and `true`. -/
theorem boolUnit_not_mem_left : ¬ typePair.1 boolUnit := by
  change ¬ (⊤ : MorphismProperty (Type 0)).llp boolUnit
  intro h
  rw [llp_eq_of_wfs (isomorphisms (Type 0)) ⊤] at h
  have hb : Function.Bijective (fun _ : Bool ↦ PUnit.unit) :=
    (bijective_iff_isIso_ofHom _).2 h
  have hfalse_true : (false : Bool) = true := hb.injective rfl
  cases hfalse_true

end TypeIdentity

end CategoryTheory.MorphismProperty.RightLiftedChecks
