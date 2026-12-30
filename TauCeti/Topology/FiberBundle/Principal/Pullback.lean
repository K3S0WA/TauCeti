/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Equiv
public import TauCeti.Topology.FiberBundle.Pullback

/-!
# Pullbacks of principal-bundle equivalences

A fibrewise equivariant equivalence pulls back along any map of bases. Its continuity follows
from the universal property of the pullback topology. In particular this restricts equivalences
to subsets of the base, by taking the map to be `Subtype.val`.

The pullback of a bundle along the identity is equivalent to the bundle
(`TauCeti.PrincipalBundle.Equiv.pullbackId`), the pullback along a composite to the iterated
pullback (`TauCeti.PrincipalBundle.Equiv.pullbackComp`), and pullbacks along equal maps are
equivalent (`TauCeti.PrincipalBundle.Equiv.pullbackCongr`).
-/

public section

open Bundle

namespace TauCeti.PrincipalBundle.Equiv

variable {B B' G : Type*} [Group G] [TopologicalSpace B']
  {P Q R : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G Q)]
  [TopologicalSpace (TotalSpace G R)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
  [∀ b, MulAction Gᵐᵒᵖ (R b)]

/-- Pull back an equivariant bundle equivalence along a map of bases. No continuity of the base
map is needed for continuity of the induced maps of pullback total spaces. -/
def pullback (ψ : PrincipalBundle.Equiv G P Q) (f : B' → B) :
    PrincipalBundle.Equiv G (f *ᵖ P) (f *ᵖ Q) where
  toEquiv x := ψ.toEquiv (f x)
  continuous_toFun := Pullback.continuous_fiberwise (Φ := fun b ↦ ψ.toEquiv b)
    ψ.continuous_toFun f
  continuous_invFun := Pullback.continuous_fiberwise (Φ := fun b ↦ (ψ.toEquiv b).symm)
    ψ.continuous_invFun f
  map_smul x p g := ψ.map_smul (f x) p g

/-- On each fibre, pullback uses the original equivalence at the image base point. -/
theorem pullback_toEquiv (ψ : PrincipalBundle.Equiv G P Q) (f : B' → B) (x : B') :
    (ψ.pullback f).toEquiv x = ψ.toEquiv (f x) :=
  (rfl)

-- After rewriting the fibre equivalences, `rfl` identifies the fibre at `x` of each
-- pullback with its original fibre at `f x` in the following three laws.
@[simp]
theorem pullback_refl (f : B' → B) :
    (refl G P).pullback f = refl G (f *ᵖ P) :=
  ext fun x p ↦ by
    rw [pullback_toEquiv, refl_toEquiv, refl_toEquiv]
    rfl

@[simp]
theorem pullback_symm (ψ : PrincipalBundle.Equiv G P Q) (f : B' → B) :
    ψ.symm.pullback f = (ψ.pullback f).symm :=
  ext fun x p ↦ by
    rw [pullback_toEquiv, symm_toEquiv, symm_toEquiv, pullback_toEquiv]
    rfl

@[simp]
theorem pullback_trans (ψ : PrincipalBundle.Equiv G P Q) (φ : PrincipalBundle.Equiv G Q R)
    (f : B' → B) :
    (ψ.trans φ).pullback f = (ψ.pullback f).trans (φ.pullback f) :=
  ext fun x p ↦ by
    rw [pullback_toEquiv, trans_toEquiv, trans_toEquiv, pullback_toEquiv,
      pullback_toEquiv]
    rfl

variable (G P)

/-- The pullback of `P` along the identity is equivalent to `P`, by the identity on the fibres. -/
def pullbackId [TopologicalSpace B] (hP : Continuous (π G P)) :
    PrincipalBundle.Equiv G ((id : B → B) *ᵖ P) P where
  toEquiv x := _root_.Equiv.refl (P x)
  continuous_toFun := Pullback.continuous_lift G P id
  continuous_invFun := Pullback.continuous_iff.2 ⟨hP, continuous_id⟩
  map_smul _ _ _ := rfl

/-- On fibres, `TauCeti.PrincipalBundle.Equiv.pullbackId` is the identity. -/
theorem pullbackId_toEquiv [TopologicalSpace B] (hP : Continuous (π G P)) (x : B) :
    (pullbackId G P hP).toEquiv x = _root_.Equiv.refl (P x) :=
  (rfl)

/-- The pullback of `P` along `f ∘ g` is equivalent to the pullback along `g` of the pullback along
`f`, by the identity on the fibres. -/
def pullbackComp {B'' : Type*} [TopologicalSpace B''] (f : B' → B) {g : B'' → B'}
    (hg : Continuous g) :
    PrincipalBundle.Equiv G ((f ∘ g) *ᵖ P) (g *ᵖ (f *ᵖ P)) where
  toEquiv x := _root_.Equiv.refl (P (f (g x)))
  continuous_toFun := Pullback.continuous_iff.2 ⟨Pullback.continuous_proj G P _,
    Pullback.continuous_iff.2 ⟨hg.comp (Pullback.continuous_proj G P _),
      Pullback.continuous_lift G P _⟩⟩
  continuous_invFun := Pullback.continuous_iff.2 ⟨Pullback.continuous_proj G (f *ᵖ P) _,
    (Pullback.continuous_lift G P f).comp (Pullback.continuous_lift G (f *ᵖ P) g)⟩
  map_smul _ _ _ := rfl

/-- On fibres, `TauCeti.PrincipalBundle.Equiv.pullbackComp` is the identity. -/
theorem pullbackComp_toEquiv {B'' : Type*} [TopologicalSpace B''] (f : B' → B) {g : B'' → B'}
    (hg : Continuous g) (x : B'') :
    (pullbackComp G P f hg).toEquiv x = _root_.Equiv.refl (P (f (g x))) :=
  (rfl)

/-- Pullbacks along equal maps are equivalent. -/
def pullbackCongr {f g : B' → B} (h : f = g) : PrincipalBundle.Equiv G (f *ᵖ P) (g *ᵖ P) :=
  h ▸ refl G (f *ᵖ P)

/-- The equivalence of the pullbacks along `f` and `f` is the identity. -/
@[simp]
theorem pullbackCongr_rfl (f : B' → B) : pullbackCongr G P (rfl : f = f) = refl G (f *ᵖ P) :=
  (rfl)

end TauCeti.PrincipalBundle.Equiv
