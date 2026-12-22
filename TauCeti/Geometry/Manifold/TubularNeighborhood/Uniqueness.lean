/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.VectorBundle.Affine
public import Mathlib.Topology.UnitInterval

/-!
# Tubular isotopies with a fibrewise-linear endpoint comparison

This file supplies the comparison data used in the corrected uniqueness theorem for tubular
neighbourhoods.  If `f : E → M` and `g : E' → M` are tubular identifications and
`Φ : E → E'` is a vector-bundle isomorphism, the endpoint relation is `H₁ = g ∘ Φ`.  Equivalently,
`g` is obtained from `H₁` by precomposition with `Φ⁻¹`.  The second form is Schultz's `g = Φ H₁`;
`comparison_precompose_one` below states it explicitly.

The interfaces here are topological.  Constructing the required isotopy between two arbitrary
smooth tubular neighbourhoods requires additional smooth or first-order transition arguments;
those arguments are not hidden in these definitions.
-/

public section

open Set Function Topology Bundle

namespace TauCeti

variable {B F N : Type*} {E : B → Type*}
variable [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace N]

/-- A homeomorphism of a total space which covers the identity and is a linear equivalence on
each fibre.  No connectedness or isotopy-to-the-identity condition is imposed. -/
structure FiberwiseLinearHomeomorph (F : Type*) (E : B → Type*)
    [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] where
  toHomeomorph : TotalSpace F E ≃ₜ TotalSpace F E
  linear : ∀ x, E x ≃ₗ[ℝ] E x
  apply_eq : ∀ p, toHomeomorph p = TotalSpace.mk' F p.proj (linear p.proj p.snd)

namespace FiberwiseLinearHomeomorph

variable (Φ Ψ : FiberwiseLinearHomeomorph F E)

/-- The identity fibrewise-linear homeomorphism. -/
@[expose] def refl : FiberwiseLinearHomeomorph F E where
  toHomeomorph := Homeomorph.refl _
  linear x := LinearEquiv.refl ℝ (E x)
  apply_eq _ := rfl

/-- Composition of fibrewise-linear homeomorphisms. -/
@[expose] def trans : FiberwiseLinearHomeomorph F E where
  toHomeomorph := Φ.toHomeomorph.trans Ψ.toHomeomorph
  linear x := (Φ.linear x).trans (Ψ.linear x)
  apply_eq p := by rw [Homeomorph.trans_apply, Φ.apply_eq, Ψ.apply_eq]; rfl

/-- The inverse fibrewise-linear homeomorphism. -/
@[expose] def symm : FiberwiseLinearHomeomorph F E where
  toHomeomorph := Φ.toHomeomorph.symm
  linear x := (Φ.linear x).symm
  apply_eq p := by
    apply Φ.toHomeomorph.injective
    rw [Φ.toHomeomorph.apply_symm_apply, Φ.apply_eq]
    simp

/-- The comparison covers the identity on the base. -/
theorem proj_apply (p : TotalSpace F E) : (Φ.toHomeomorph p).proj = p.proj := by
  rw [Φ.apply_eq]

@[simp] theorem refl_apply (p : TotalSpace F E) :
    (refl (F := F) (E := E)).toHomeomorph p = p := rfl

@[simp] theorem trans_apply (p : TotalSpace F E) :
    (Φ.trans Ψ).toHomeomorph p = Ψ.toHomeomorph (Φ.toHomeomorph p) := rfl

@[simp] theorem symm_apply (p : TotalSpace F E) :
    Φ.symm.toHomeomorph p = Φ.toHomeomorph.symm p := rfl

/-- A fibrewise-linear homeomorphism fixes every zero vector. -/
theorem map_zeroSection (x : B) :
    Φ.toHomeomorph (zeroSection F E x) = zeroSection F E x := by
  rw [Φ.apply_eq]
  change TotalSpace.mk' F x (Φ.linear x 0) = TotalSpace.mk' F x 0
  rw [map_zero]

/-- Restrict a comparison to an invariant open domain. -/
@[expose] def restrict {U : Set (TotalSpace F E)} (hU : MapsTo Φ.toHomeomorph U U) : U → U :=
  fun u => ⟨Φ.toHomeomorph u, hU u.property⟩

/-- The inverse restriction on a domain invariant under both directions. -/
@[expose] def restrictSymm {U : Set (TotalSpace F E)}
    (hU : MapsTo Φ.toHomeomorph.symm U U) : U → U :=
  fun u => ⟨Φ.toHomeomorph.symm u, hU u.property⟩

/-- The homeomorphism induced on a domain invariant under both directions. -/
@[expose] def restrictHomeomorph {U : Set (TotalSpace F E)}
    (hU : MapsTo Φ.toHomeomorph U U) (hUsymm : MapsTo Φ.toHomeomorph.symm U U) : U ≃ₜ U where
  toFun := Φ.restrict hU
  invFun := Φ.restrictSymm hUsymm
  left_inv u := Subtype.ext (Φ.toHomeomorph.symm_apply_apply u)
  right_inv u := Subtype.ext (Φ.toHomeomorph.apply_symm_apply u)
  continuous_toFun :=
    (Φ.toHomeomorph.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (Φ.toHomeomorph.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Schultz's left action of a bundle comparison on an identification map: precompose with the
inverse comparison. -/
@[expose] def precompose {U : Set (TotalSpace F E)}
    (hUsymm : MapsTo Φ.toHomeomorph.symm U U) (k : U → N) : U → N :=
  fun u => k (Φ.restrictSymm hUsymm u)

end FiberwiseLinearHomeomorph

namespace IsTubularNeighborhood

variable {f : B → N} {U : Set (TotalSpace F E)} {toFun : U → N}

/-- Postcompose a tubular identification with an ambient homeomorphism fixing the core. -/
theorem postcomposeHomeomorph (T : IsTubularNeighborhood f U toFun) (e : N ≃ₜ N)
    (he : ∀ x, e (f x) = f x) : IsTubularNeighborhood f U (fun u => e (toFun u)) where
  isOpen := T.isOpen
  zero_mem := T.zero_mem
  fiberwise_starConvex := T.fiberwise_starConvex
  isOpenEmbedding := by
    simpa only [Function.comp_def] using e.isOpenEmbedding.comp T.isOpenEmbedding
  isEmbedding_f := T.isEmbedding_f
  map_zeroSection x := by rw [T.map_zeroSection, he]
  continuous_radial := T.continuous_radial

/-- Precompose a tubular identification with a fibrewise-linear comparison which preserves the
domain in both directions. -/
theorem precomposeFiberwiseLinearHomeomorph (T : IsTubularNeighborhood f U toFun)
    (Φ : FiberwiseLinearHomeomorph F E) (hU : MapsTo Φ.toHomeomorph U U)
    (hUsymm : MapsTo Φ.toHomeomorph.symm U U) :
    IsTubularNeighborhood f U (fun u => toFun (Φ.restrict hU u)) where
  isOpen := T.isOpen
  zero_mem := T.zero_mem
  fiberwise_starConvex := T.fiberwise_starConvex
  isOpenEmbedding := by
    change IsOpenEmbedding (toFun ∘ (Φ.restrictHomeomorph hU hUsymm : U → U))
    exact T.isOpenEmbedding.comp (Φ.restrictHomeomorph hU hUsymm).isOpenEmbedding
  isEmbedding_f := T.isEmbedding_f
  map_zeroSection x := by
    have hz : Φ.restrict hU ⟨zeroSection F E x, T.zero_mem x⟩ =
        ⟨zeroSection F E x, T.zero_mem x⟩ := Subtype.ext (Φ.map_zeroSection x)
    rw [hz, T.map_zeroSection]
  continuous_radial := T.continuous_radial

end IsTubularNeighborhood

/-- A jointly continuous family of tubular identifications on a fixed common shrunk domain. -/
structure IsTubularIsotopy (f : B → N) (U : Set (TotalSpace F E))
    (H : unitInterval × U → N) : Prop where
  continuous : Continuous H
  slice : ∀ t, IsTubularNeighborhood f U (fun u => H (t, u))

/-- The total time-space domain of a tubular isotopy, as a subset of the product of the time
interval and the total space. -/
def tubularIsotopyDomain (U : Set (TotalSpace F E)) :
    Set (unitInterval × TotalSpace F E) := Set.univ ×ˢ U

theorem isOpen_tubularIsotopyDomain {f : B → N} {U : Set (TotalSpace F E)}
    {H : unitInterval × U → N} (hH : IsTubularIsotopy f U H) :
    IsOpen (tubularIsotopyDomain U) :=
  isOpen_univ.prod (hH.slice 0).isOpen

/-- A tubular isotopy together with the explicit fibrewise-linear comparison at its final endpoint.
The field `endpoint_one` is `H₁ = g ∘ Φ`; `comparison_precompose_one` converts it to `Φ H₁ = g`. -/
structure TubularIsotopyLinearComparison (f : B → N) (U : Set (TotalSpace F E))
    (toFun₀ toFun₁ : U → N) where
  H : unitInterval × U → N
  isTubularIsotopy : IsTubularIsotopy f U H
  comparison : FiberwiseLinearHomeomorph F E
  mapsTo : MapsTo comparison.toHomeomorph U U
  mapsTo_symm : MapsTo comparison.toHomeomorph.symm U U
  endpoint_zero : ∀ u, H (0, u) = toFun₀ u
  endpoint_one : ∀ u, H (1, u) = toFun₁ (comparison.restrict mapsTo u)

namespace TubularIsotopyLinearComparison

variable {f : B → N} {U : Set (TotalSpace F E)} {toFun₀ toFun₁ : U → N}

/-- The exact corrected endpoint law `Φ H₁ = g`, with the action given by inverse precomposition. -/
theorem comparison_precompose_one (I : TubularIsotopyLinearComparison f U toFun₀ toFun₁) :
    I.comparison.precompose I.mapsTo_symm (fun u => I.H (1, u)) = toFun₁ := by
  funext u
  rw [FiberwiseLinearHomeomorph.precompose, I.endpoint_one]
  congr 1
  apply Subtype.ext
  exact I.comparison.toHomeomorph.apply_symm_apply u

/-- Package an isotopy and a comparison without changing either endpoint. -/
def ofIsotopy (H : unitInterval × U → N) (hH : IsTubularIsotopy f U H)
    (Φ : FiberwiseLinearHomeomorph F E) (hU : MapsTo Φ.toHomeomorph U U)
    (hUsymm : MapsTo Φ.toHomeomorph.symm U U) (h₀ : ∀ u, H (0, u) = toFun₀ u)
    (h₁ : ∀ u, H (1, u) = toFun₁ (Φ.restrict hU u)) :
    TubularIsotopyLinearComparison f U toFun₀ toFun₁ where
  H := H
  isTubularIsotopy := hH
  comparison := Φ
  mapsTo := hU
  mapsTo_symm := hUsymm
  endpoint_zero := h₀
  endpoint_one := h₁

end TubularIsotopyLinearComparison

end TauCeti
