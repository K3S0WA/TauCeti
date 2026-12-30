/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient

/-!
# The smash product of two pointed spaces

The smash product `X ∧ Y = (X × Y) / (X ∨ Y)` of two pointed spaces `(X, x₀)` and `(Y, y₀)` is the
quotient of the product by the wedge `{x₀} × Y ∪ X × {y₀}`, with the quotient topology
(`TauCeti.SmashSpace`). This file gives its universal property (`TauCeti.SmashSpace.lift`), its
functoriality (`TauCeti.SmashSpace.map`) and its symmetry (`TauCeti.SmashSpace.swap`).

The topology is the one of the quotient in topological spaces. With it, the smash product is not
associative in general.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0 (the smash product).
-/

public section

noncomputable section

open Set Topology

universe u v

namespace TauCeti

variable (X : Type u) [TopologicalSpace X] (x₀ : X) (Y : Type u) [TopologicalSpace Y] (y₀ : Y)

/-- The topological pair `(X × Y, {x₀} × Y ∪ X × {y₀})` whose pointed quotient is the smash
product. -/
abbrev smashSpacePair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (X × Y)) {p | p.1 = x₀ ∨ p.2 = y₀}

/-- The **smash product** `X ∧ Y = (X × Y) / ({x₀} × Y ∪ X × {y₀})` of two pointed spaces, with the
quotient topology. Both spaces are in one universe, because the quotient is formed for a pair of
objects of `TopCat`. -/
def SmashSpace : Type u :=
  (smashSpacePair X x₀ Y y₀).ordinaryPairQuotient

instance : TopologicalSpace (SmashSpace X x₀ Y y₀) :=
  inferInstanceAs (TopologicalSpace (smashSpacePair X x₀ Y y₀).ordinaryPairQuotient)

namespace SmashSpace

variable {X x₀ Y y₀}

/-- The projection `X × Y → X ∧ Y`. -/
def mk : C(X × Y, SmashSpace X x₀ Y y₀) :=
  (smashSpacePair X x₀ Y y₀).ordinaryPairQuotientπ.hom

/-- The basepoint of the smash product, the image of the wedge. -/
def basepoint : SmashSpace X x₀ Y y₀ :=
  (smashSpacePair X x₀ Y y₀).ordinaryPairQuotientBasepoint

instance : Inhabited (SmashSpace X x₀ Y y₀) :=
  ⟨basepoint⟩

variable (X x₀ Y y₀) in
/-- The smash product is the pointed quotient of the pair `(X × Y, {x₀} × Y ∪ X × {y₀})`, so that
the results on pointed quotients of pairs apply to it. -/
def homeomorphOrdinaryPairQuotient :
    SmashSpace X x₀ Y y₀ ≃ₜ (smashSpacePair X x₀ Y y₀).ordinaryPairQuotient :=
  .refl _

@[simp]
theorem homeomorphOrdinaryPairQuotient_mk (p : X × Y) :
    homeomorphOrdinaryPairQuotient X x₀ Y y₀ (mk p) =
      (smashSpacePair X x₀ Y y₀).ordinaryPairQuotientπ p :=
  (rfl)

@[simp]
theorem homeomorphOrdinaryPairQuotient_basepoint :
    homeomorphOrdinaryPairQuotient X x₀ Y y₀ basepoint =
      (smashSpacePair X x₀ Y y₀).ordinaryPairQuotientBasepoint :=
  (rfl)

/-- Exactly the wedge is sent to the basepoint. -/
theorem mk_eq_basepoint_iff {p : X × Y} :
    (mk p : SmashSpace X x₀ Y y₀) = basepoint ↔ p.1 = x₀ ∨ p.2 = y₀ :=
  ((smashSpacePair X x₀ Y y₀).ordinaryPairQuotientπ_eq_basepoint_iff p).trans
    (by rw [TopPair.range_ofSubset_map]; rfl)

@[simp]
theorem mk_basepoint_left (y : Y) : (mk (x₀, y) : SmashSpace X x₀ Y y₀) = basepoint :=
  mk_eq_basepoint_iff.2 (Or.inl rfl)

@[simp]
theorem mk_basepoint_right (x : X) : (mk (x, y₀) : SmashSpace X x₀ Y y₀) = basepoint :=
  mk_eq_basepoint_iff.2 (Or.inr rfl)

/-- Two points of the product have the same image in the smash product exactly when they are equal
or both lie in the wedge. -/
theorem mk_eq_mk_iff {p q : X × Y} :
    (mk p : SmashSpace X x₀ Y y₀) = mk q ↔
      p = q ∨ (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀) := by
  refine ((smashSpacePair X x₀ Y y₀).ordinaryPairQuotientπ_eq_iff p q).trans ?_
  rw [TopPair.range_ofSubset_map]
  -- Membership in the wedge is unfolded.
  rfl

theorem mk_surjective : Function.Surjective (mk : X × Y → SmashSpace X x₀ Y y₀) := by
  intro z
  obtain ⟨p, hp⟩ | rfl :=
    (smashSpacePair X x₀ Y y₀).exists_ordinaryPairQuotientπ_or_eq_basepoint z
  · exact ⟨p, hp⟩
  · exact ⟨(x₀, y₀), mk_basepoint_left y₀⟩

variable {Z : Type v} [TopologicalSpace Z]

/-- A map out of the smash product is continuous exactly when its composite with the projection from
the product is. -/
theorem continuous_iff {f : SmashSpace X x₀ Y y₀ → Z} : Continuous f ↔ Continuous (f ∘ mk) :=
  (smashSpacePair X x₀ Y y₀).continuous_ordinaryPairQuotient_iff f

/-- The projection from the product onto the smash product is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : X × Y → SmashSpace X x₀ Y y₀) :=
  ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ by
    rw [isOpen_iff_continuous_mem, isOpen_iff_continuous_mem]
    exact continuous_iff.symm, mk_surjective⟩

/-- Continuous maps out of the smash product are determined by their composites with the projection
from the product. -/
@[ext]
theorem continuousMap_ext {f g : C(SmashSpace X x₀ Y y₀, Z)} (h : ∀ p, f (mk p) = g (mk p)) :
    f = g :=
  ContinuousMap.ext fun z ↦ by
    obtain ⟨p, rfl⟩ := mk_surjective z
    exact h p

omit [TopologicalSpace Z] in
private theorem apply_eq_of_mk_eq {f : X × Y → Z} {z : Z} (hleft : ∀ y, f (x₀, y) = z)
    (hright : ∀ x, f (x, y₀) = z) {p q : X × Y}
    (hpq : (mk p : SmashSpace X x₀ Y y₀) = mk q) : f p = f q := by
  have h (r : X × Y) (hr : r.1 = x₀ ∨ r.2 = y₀) : f r = z := by
    obtain ⟨x, y⟩ := r
    obtain rfl | rfl := hr
    exacts [hleft y, hright x]
  obtain rfl | ⟨hp, hq⟩ := mk_eq_mk_iff.1 hpq
  · rfl
  · rw [h p hp, h q hq]

/-- The **universal property** of the smash product: a continuous map `f` out of `X × Y` sending the
wedge to a point `z` descends to the smash product. -/
def lift (f : C(X × Y, Z)) (z : Z) (hleft : ∀ y, f (x₀, y) = z) (hright : ∀ x, f (x, y₀) = z) :
    C(SmashSpace X x₀ Y y₀, Z) :=
  isQuotientMap_mk.lift f fun _ _ ↦ apply_eq_of_mk_eq hleft hright

section Lift

variable (f : C(X × Y, Z)) (z : Z) (hleft : ∀ y, f (x₀, y) = z) (hright : ∀ x, f (x, y₀) = z)

@[simp]
theorem lift_mk (p : X × Y) : lift f z hleft hright (mk p) = f p :=
  DFunLike.congr_fun
    (isQuotientMap_mk.lift_comp f fun _ _ ↦ apply_eq_of_mk_eq hleft hright) p

@[simp]
theorem lift_basepoint : lift f z hleft hright basepoint = z := by
  rw [← mk_basepoint_left y₀, lift_mk, hleft]

end Lift

section Map

variable {X' Y' X'' Y'' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace X'']
  [TopologicalSpace Y''] {x₀' : X'} {y₀' : Y'} {x₀'' : X''} {y₀'' : Y''}

/-- The map of smash products `[x, y] ↦ [f x, g y]` of two pointed maps. -/
def map (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') :
    C(SmashSpace X x₀ Y y₀, SmashSpace X' x₀' Y' y₀') :=
  lift (mk.comp (f.prodMap g)) basepoint (fun y ↦ by simp [hf]) (fun x ↦ by simp [hg])

@[simp]
theorem map_mk (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') (p : X × Y) :
    map f hf g hg (mk p) = mk (f p.1, g p.2) :=
  lift_mk _ _ _ _ p

@[simp]
theorem map_basepoint (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') :
    map f hf g hg (basepoint : SmashSpace X x₀ Y y₀) = basepoint :=
  lift_basepoint _ _ _ _

@[simp]
theorem map_id : map (.id X) rfl (.id Y) rfl = .id (SmashSpace X x₀ Y y₀) := by
  ext p
  rw [map_mk]
  -- The identity maps are evaluated.
  rfl

theorem map_comp (f' : C(X', X'')) (hf' : f' x₀' = x₀'') (g' : C(Y', Y'')) (hg' : g' y₀' = y₀'')
    (f : C(X, X')) (hf : f x₀ = x₀') (g : C(Y, Y')) (hg : g y₀ = y₀') :
    map (f'.comp f) ((congrArg f' hf).trans hf') (g'.comp g) ((congrArg g' hg).trans hg') =
      (map f' hf' g' hg').comp (map f hf g hg) := by
  ext p
  simp

end Map

variable (X x₀ Y y₀) in
/-- The symmetry `[x, y] ↦ [y, x]` of the smash product. -/
def swap : SmashSpace X x₀ Y y₀ ≃ₜ SmashSpace Y y₀ X x₀ where
  toFun := lift (mk.comp .prodSwap) basepoint (by simp) (by simp)
  invFun := lift (mk.comp .prodSwap) basepoint (by simp) (by simp)
  left_inv z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    simp
  right_inv z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    simp
  continuous_toFun := (lift _ _ _ _).continuous
  continuous_invFun := (lift _ _ _ _).continuous

@[simp]
theorem swap_mk (p : X × Y) : swap X x₀ Y y₀ (mk p) = mk p.swap :=
  lift_mk (mk.comp .prodSwap) basepoint (by simp) (by simp) p

@[simp]
theorem swap_basepoint : swap X x₀ Y y₀ basepoint = basepoint :=
  lift_basepoint (mk.comp .prodSwap) basepoint (by simp) (by simp)

@[simp]
theorem swap_symm : (swap X x₀ Y y₀).symm = swap Y y₀ X x₀ :=
  (rfl)

end SmashSpace

end TauCeti
