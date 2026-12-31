/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.HomologyTheory

/-!
# Homology theories that vanish in negative degrees

Many homology theories, such as bordism, are given by functors `Fₙ` for natural numbers `n` only.
If these satisfy the axioms, and `F₀(X) ⟶ F₀(X, A)` is an epimorphism for every CW pair `(X, A)`,
then they form an unreduced homology theory with value zero in negative degrees. The epimorphism is
the exactness of `E₀(X) ⟶ E₀(X, A) ⟶ E₋₁(A)`.

## Main definitions

* `TauCeti.UnreducedHomologyTheory.extendByZero`: the homology theory given by functors and
  connecting maps in nonnegative degrees.

## Main results

* `TauCeti.UnreducedHomologyTheory.extendE_natCast`,
  `TauCeti.UnreducedHomologyTheory.extendδ_natCast`: its functors and connecting maps in degrees
  `n ≥ 0` are the given ones.
* `TauCeti.UnreducedHomologyTheory.isZero_extendE_of_neg`: it vanishes in negative degrees.

## References

* A. Hatcher, *Algebraic Topology*, §2.3, pp. 160–161 (the axioms for homology).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex ZeroObject

namespace TauCeti

namespace UnreducedHomologyTheory

section Extend

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (F : ℕ → CWPair.{u} ⥤ C)

/-- Functors on CW pairs indexed by the natural numbers, extended by zero to negative degrees. -/
@[expose] def extendE : ℤ → CWPair.{u} ⥤ C
  | .ofNat n => F n
  | .negSucc _ => (Functor.const _).obj 0

variable {F} in
/-- Connecting maps in nonnegative degrees, extended by zero to negative degrees. -/
@[expose] def extendδ (d : ∀ n, F (n + 1) ⟶ CWPair.subspace ⋙ F n) :
    ∀ n : ℤ, extendE F (n + 1) ⟶ CWPair.subspace ⋙ extendE F n
  | .ofNat n => d n
  | .negSucc _ => { app _ := 0, naturality _ _ _ := comp_zero.trans zero_comp.symm }

end Extend

variable {C : Type*} [Category* C] [Abelian C] (F : ℕ → CWPair.{u} ⥤ C)
  (d : ∀ n, F (n + 1) ⟶ CWPair.subspace ⋙ F n)

/-- **Extension by zero.** Functors `Fₙ` on CW pairs and connecting maps `Fₙ₊₁(X, A) ⟶ Fₙ(A)`, for
natural numbers `n`, that satisfy the axioms, and for which `F₀(X) ⟶ F₀(X, A)` is an epimorphism,
form a homology theory with value zero in negative degrees. -/
@[expose, simps E δ]
def extendByZero
    (homotopy : ∀ n {X Y : CWPair.{u}} {f g : X ⟶ Y}, TopPair.Homotopic f.hom g.hom →
      (F n).map f = (F n).map g)
    (ambient : ∀ n X, (ComposableArrows.mk₂ ((F n).map (CWPair.subspaceι.app X))
      ((F n).map (CWPair.ambientπ.app X))).Exact)
    (subspace : ∀ n X, (ComposableArrows.mk₂ ((d n).app X)
      ((F n).map (CWPair.subspaceι.app X))).Exact)
    (pair : ∀ n X, (ComposableArrows.mk₂ ((F (n + 1)).map (CWPair.ambientπ.app X))
      ((d n).app X)).Exact)
    (epi : ∀ X, Epi ((F 0).map (CWPair.ambientπ.app X)))
    (excision : ∀ n (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]
      (A B : CWComplex.Subcomplex (univ : Set X)), (A : Set X) ∪ B = univ →
      IsIso ((F n).map (CWPair.excision A B)))
    (sigma : ∀ n {ι : Type u} (X : ι → CWPair.{u}),
      IsColimit (Cofan.mk ((F n).obj (CWPair.sigma X)) fun i ↦ (F n).map (CWPair.sigmaι X i))) :
    UnreducedHomologyTheory.{u} C where
  E := extendE F
  δ := extendδ d
  map_eq_of_homotopic n _ _ _ _ h := match n with
    | .ofNat n => homotopy n h
    | .negSucc _ => rfl
  exact_ambient
    | .ofNat n, X => ambient n X
    | .negSucc _, _ => (ShortComplex.exact_of_isZero_X₂ (.mk (𝟙 (0 : C)) (𝟙 0)
        ((isZero_zero C).eq_of_src _ _)) (isZero_zero C)).exact_toComposableArrows
  exact_subspace
    | .ofNat n, X => subspace n X
    | .negSucc n, X => (ShortComplex.exact_of_isZero_X₂
        (.mk ((extendδ d (.negSucc n)).app X) (𝟙 (0 : C)) ((isZero_zero C).eq_of_tgt _ _))
          (isZero_zero C)).exact_toComposableArrows
  exact_pair
    | .ofNat n, X => pair n X
    | .negSucc 0, X => ((ShortComplex.exact_iff_epi (.mk ((F 0).map (CWPair.ambientπ.app X))
        (0 : _ ⟶ (0 : C)) comp_zero) rfl).2 (epi X)).exact_toComposableArrows
    | .negSucc (_ + 1), _ => (ShortComplex.exact_of_isZero_X₂ (.mk (𝟙 (0 : C)) (0 : _ ⟶ (0 : C))
        comp_zero) (isZero_zero C)).exact_toComposableArrows
  isIso_map_excision n X _ _ A B h := match n with
    | .ofNat n => excision n X A B h
    | .negSucc _ => inferInstanceAs (IsIso (𝟙 (0 : C)))
  sigmaIsColimit n _ X := match n with
    | .ofNat n => sigma n X
    | .negSucc _ => Cofan.IsColimit.mk _ (fun _ ↦ 0)
        (fun _ _ ↦ (isZero_zero C).eq_of_src _ _) fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _

/-- In degree `n ≥ 0` the extension by zero is the given functor. -/
@[simp] lemma extendE_natCast (n : ℕ) : extendE F n = F n := rfl

/-- In degree `n ≥ 0` the connecting map of the extension by zero is the given one. -/
@[simp] lemma extendδ_natCast (n : ℕ) : extendδ d n = d n := rfl

variable {F} in
/-- The extension by zero vanishes in negative degrees. -/
lemma isZero_extendE_of_neg {n : ℤ} (hn : n < 0) (X : CWPair.{u}) :
    IsZero ((extendE F n).obj X) := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact isZero_zero C

end UnreducedHomologyTheory

end TauCeti
