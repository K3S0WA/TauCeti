/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.Smash
public import TauCeti.Topology.Constructions.SmashSpace

/-!
# The two topologies on the smash product of based spaces

The smash product `TauCeti.BasedTopologicalSpace.smash` is a quotient of the compactly generated
product `k(X × Y)`, and `TauCeti.SmashSpace` is the same quotient of the product `X × Y`. The
identity on points is a natural continuous bijection from the first to the second
(`TauCeti.BasedTopologicalSpace.smash.toSmashSpace`), and a homeomorphism if `X × Y` is compactly
generated (`TauCeti.BasedTopologicalSpace.smash.homeomorphSmashSpace`), for example if `X` and `Y`
are compactly generated and one of them is locally compact.
-/

public section

noncomputable section

universe u

namespace TauCeti.BasedTopologicalSpace.smash

variable {X X' Y Y' : BasedTopologicalSpace.{u}}

/-- The continuous map `x ∧ y ↦ x ∧ y` from the quotient of `k(X × Y)` to the quotient of
`X × Y`. -/
def toSmashSpace (X Y : BasedTopologicalSpace.{u}) :
    Hom (smash X Y) ⟨SmashSpace X.carrier X.basepoint Y.carrier Y.basepoint, .basepoint⟩ :=
  lift (fun x y ↦ SmashSpace.mk (x, y))
    ((map_continuous _).comp (KelleyProd.continuous_fst.prodMk KelleyProd.continuous_snd))
    SmashSpace.mk_basepoint_left SmashSpace.mk_basepoint_right

@[simp]
lemma toSmashSpace_mk (x : X.carrier) (y : Y.carrier) :
    toSmashSpace X Y (mk x y) = SmashSpace.mk (x, y) :=
  lift_mk (Z := ⟨SmashSpace X.carrier X.basepoint Y.carrier Y.basepoint, .basepoint⟩)
    (fun x y ↦ SmashSpace.mk (x, y)) _ _ _ x y

/-- The comparison of the two smash products is a bijection. -/
lemma bijective_toSmashSpace (X Y : BasedTopologicalSpace.{u}) :
    Function.Bijective (toSmashSpace X Y) := by
  refine ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_mk_eq z
    obtain ⟨x', y', rfl⟩ := exists_mk_eq w
    rw [toSmashSpace_mk, toSmashSpace_mk, SmashSpace.mk_eq_mk_iff, Prod.mk_inj] at h
    exact mk_eq_mk_iff.2 h
  · obtain ⟨p, rfl⟩ := SmashSpace.mk_surjective z
    exact ⟨mk p.1 p.2, toSmashSpace_mk _ _⟩

/-- The comparison of the two smash products is natural. -/
lemma toSmashSpace_map (f : Hom X X') (g : Hom Y Y') (z : (smash X Y).carrier) :
    toSmashSpace X' Y' (map f g z) =
      SmashSpace.map f.toContinuousMap f.map_basepoint g.toContinuousMap g.map_basepoint
        (toSmashSpace X Y z) := by
  induction z using ind with | h x y
  rw [map_mk, toSmashSpace_mk, toSmashSpace_mk, SmashSpace.map_mk]
  -- The based maps and their underlying continuous maps have the same values.
  rfl

/-- **The two smash products are homeomorphic** if the product `X × Y` is compactly generated. -/
def homeomorphSmashSpace (X Y : BasedTopologicalSpace.{u})
    [UCompactlyGeneratedSpace.{u} (X.carrier × Y.carrier)] :
    (smash X Y).carrier ≃ₜ SmashSpace X.carrier X.basepoint Y.carrier Y.basepoint where
  toEquiv := .ofBijective _ (bijective_toSmashSpace X Y)
  continuous_toFun := map_continuous (toSmashSpace X Y)
  continuous_invFun := by
    refine (SmashSpace.continuous_iff (X := X.carrier) (Y := Y.carrier)).2
      ((continuous_mk (X := X) (Y := Y) continuous_fst continuous_snd).congr ?_)
    exact fun p ↦ ((Equiv.ofBijective _ (bijective_toSmashSpace X Y)).symm_apply_eq.2
      (toSmashSpace_mk p.1 p.2).symm).symm

@[simp]
lemma homeomorphSmashSpace_apply [UCompactlyGeneratedSpace.{u} (X.carrier × Y.carrier)]
    (z : (smash X Y).carrier) : homeomorphSmashSpace X Y z = toSmashSpace X Y z :=
  (rfl)

end TauCeti.BasedTopologicalSpace.smash
