/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.PairConnecting
public import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWMappingCylinder
import TauCeti.Algebra.Category.Grp.CommSq
import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import TauCeti.CategoryTheory.Abelian.CommSq.Ladder

/-!
# The Mayer–Vietoris property of reduced cohomology theories

Let `E` be a reduced cohomology theory with values in an abelian category. The connecting morphism
`X/A ⟶ ΣA` of a CW pair continues its exact sequence to
`Eⁿ(ΣX) → Eⁿ(ΣA) → Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A)`. The structure `TauCeti.ReducedCohomologyTheory` asks
for exactness at `Eⁿ(X)`. This file proves exactness at `Eⁿ(ΣA)`
(`TauCeti.ReducedCohomologyTheory.exact_map_pairConnecting`) or, by the suspension isomorphism, of
`Eⁿ⁻¹(X) → Eⁿ⁻¹(A) → Eⁿ(X/A)`
(`TauCeti.ReducedCohomologyTheory.exact_suspensionIso_hom_app_comp_map_pairConnecting`).

Let `A` and `B` be subcomplexes with `A ∪ B = X` which contain the basepoint. Then the sequence
`Eⁿ(X) → Eⁿ(A) ⊞ Eⁿ(B) → Eⁿ(A ∩ B)` is exact
(`TauCeti.ReducedCohomologyTheory.exact_shortComplex'_of_sup_eq_top`). For values in abelian groups
this says that classes on `A` and `B` with the same restriction to `A ∩ B` come from a class on `X`
(`TauCeti.ReducedCohomologyTheory.exists_map_eq_of_sup_eq_top`), the property under which Brown's
theorem represents the theory.

The proof compares the exact sequences of the CW pairs `(A, A ∩ B)` and `(X, B)`, which have
homeomorphic quotients. This works for any two pairs related by a closed map which is a bijection
off the subcomplexes (`TauCeti.ReducedCohomologyTheory.exact_shortComplex'_of_bijOn`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 (Mayer–Vietoris
  sequences) and Section 4.E (reduced cohomology theories on pointed CW complexes).
-/

public section

noncomputable section

universe w u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti.ReducedCohomologyTheory

open BasedTopologicalSpace (isPointedCW isPointedCW_ofSubset isPointedCW_of_cwComplex ofSubset
  ofSubsetι ofSubsetι_apply)
open PointedCWHomotopyCat

variable {C : Type*} [Category* C] [Abelian C] (E : ReducedCohomologyTheory.{u} C) (n : ℤ)

/-- Composing with a basepoint-constant map gives a basepoint-constant map. -/
private theorem comp_homMk_const {X Y Z : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} {hZ : isPointedCW Z} (f : of X hX ⟶ of Y hY) :
    f ≫ homMk (hY := hZ) ⟨.const _ Z.basepoint, rfl⟩ = homMk ⟨.const _ Z.basepoint, rfl⟩ := by
  obtain ⟨g, rfl⟩ := homMk_surjective f
  rw [← homMk_comp]
  exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦
    BasedTopologicalSpace.Hom.comp_apply _ _ x))

/-- Let `c : Q ⟶ R` have constant composite with `f : P ⟶ Q`, such that every morphism on `Q` with
constant composite with `f` factors through `c`. Then `Eⁿ(R) → Eⁿ(Q) → Eⁿ(P)` is exact. -/
private theorem exact_map_of_forall_exists_comp_eq {P : BasedTopologicalSpace.{u}}
    {hP : isPointedCW P} {Q R : PointedCWHomotopyCat.{u}} (f : of P hP ⟶ Q) (c : Q ⟶ R)
    (hc : (E.E n).map c.op ≫ (E.E n).map f.op = 0)
    (h : ∀ ⦃Z : BasedTopologicalSpace.{u}⦄ ⦃hZ : isPointedCW Z⦄ (g : Q ⟶ of Z hZ),
      f ≫ g = homMk ⟨.const _ Z.basepoint, rfl⟩ → ∃ d, c ≫ d = g) :
    (ShortComplex.mk _ _ hc).Exact := by
  obtain ⟨X, _, _, _, A, hA, e, e₁, he⟩ := exists_subcomplex_of_hom f
  -- The collapse `X ⟶ X/A` factors through `c`.
  obtain ⟨d, hd⟩ := h (e₁.inv ≫ pairQuotientπ X A hA) <| by
    rw [show f = e.inv ≫ ofSubcomplexι X A hA ≫ e₁.hom by simp [he]]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ofSubcomplexι_comp_pairQuotientπ]
    exact comp_homMk_const e.inv
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T y hy ↦ ?_
  dsimp at y hy
  obtain ⟨T', π, hπ, z, hz⟩ := ((E.exact_pairQuotient n X A hA).exact 0).exact_up_to_refinements
    (y ≫ (E.E n).map e₁.hom.op) <| by
      -- The second map of the short complex is the restriction to `A`.
      change (y ≫ (E.E n).map e₁.hom.op) ≫ (E.E n).map (ofSubcomplexι X A hA).op = 0
      rw [Category.assoc, ← Functor.map_comp, ← op_comp, he, op_comp, Functor.map_comp,
        reassoc_of% hy, zero_comp]
  refine ⟨T', π, hπ, z ≫ (E.E n).map d.op, ?_⟩
  -- The first map of the short complex is induced by the collapse.
  replace hz : π ≫ y ≫ (E.E n).map e₁.hom.op = z ≫ (E.E n).map (pairQuotientπ X A hA).op := hz
  dsimp
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, hd, op_comp, Functor.map_comp,
    ← reassoc_of% hz, ← Functor.map_comp, ← op_comp]
  simp

/-- For subspaces `A` and `B` of `X` and `K = A ∩ B`, read as a subspace of `A`, the inclusions of
`K` into `A` and `B` are up to isomorphism those of `A ∩ B`. -/
private theorem exists_iso_ofSubset {X : BasedTopologicalSpace.{u}} {A B : Set X.carrier}
    (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B) {K : Set (ofSubset X A hA).carrier}
    (hK : K = Subtype.val ⁻¹' B)
    (hKA : (ofSubset X A hA).basepoint ∈ K) (cA : isPointedCW (ofSubset X A hA))
    (cB : isPointedCW (ofSubset X B hB))
    (cAB : isPointedCW (ofSubset X (A ∩ B) ⟨hA, hB⟩))
    (cK : isPointedCW (ofSubset (ofSubset X A hA) K hKA)) :
    ∃ (s : ofSubset (ofSubset X A hA) K hKA ⟶ ofSubset X B hB)
      (i : of (ofSubset X (A ∩ B) ⟨hA, hB⟩) cAB ≅ of (ofSubset (ofSubset X A hA) K hKA) cK),
      ofSubsetι (ofSubset X A hA) hKA ≫ ofSubsetι X hA = s ≫ ofSubsetι X hB ∧
        i.hom ≫ homMk (hY := cA) (ofSubsetι (ofSubset X A hA) hKA) =
          homMk ⟨ContinuousMap.inclusion inter_subset_left, rfl⟩ ∧
        i.hom ≫ homMk (hY := cB) s = homMk ⟨ContinuousMap.inclusion inter_subset_right, rfl⟩ := by
  subst hK
  let s : ofSubset (ofSubset X A hA) _ hKA ⟶ ofSubset X B hB :=
    ⟨⟨fun y ↦ ⟨y.val.val, y.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩, rfl⟩
  let e : (ofSubset X (A ∩ B) ⟨hA, hB⟩).carrier ≃ₜ (ofSubset (ofSubset X A hA) _ hKA).carrier :=
    { toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun y := ⟨y.val.val, y.val.property, y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  refine ⟨s, isoOfHomeo e rfl, BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ ?_,
    ?_, ?_⟩
  · refine (BasedTopologicalSpace.Hom.comp_apply _ _ x).trans <|
      ((ofSubsetι_apply X hA _).trans ?_).trans (BasedTopologicalSpace.Hom.comp_apply _ _ x).symm
    exact (congrArg Subtype.val (ofSubsetι_apply (ofSubset X A hA) hKA x)).trans
      (ofSubsetι_apply X hB (s.toContinuousMap x)).symm
  all_goals
    rw [isoOfHomeo_hom]
    refine (homMk_comp _ _).symm.trans <| congrArg homMk <| BasedTopologicalSpace.Hom.ext <|
      ContinuousMap.ext fun x ↦ (BasedTopologicalSpace.Hom.comp_apply _ _ x).trans ?_
  · exact ofSubsetι_apply (ofSubset X A hA) hKA (e x)
  · rfl

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [hX : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]

/-- **Exactness at `Eⁿ(ΣA)`.** For a CW pair `(X, A)` the sequence `Eⁿ(ΣX) → Eⁿ(ΣA) → Eⁿ(X/A)` is
exact, where the second map is induced by the connecting morphism `X/A ⟶ ΣA`. -/
theorem exact_map_pairConnecting (A : CWComplex.Subcomplex (univ : Set X.carrier))
    (hA : X.basepoint ∈ A) :
    (ComposableArrows.mk₂ ((E.E n).map (reducedSuspension.map (ofSubcomplexι X A hA)).op)
      ((E.E n).map (pairConnecting X A hA).op)).Exact :=
  (exact_map_of_forall_exists_comp_eq E n (pairConnecting X A hA)
    (reducedSuspension.map (ofSubcomplexι X A hA)) (by
      rw [← Functor.map_comp, ← op_comp, pairConnecting_comp_reducedSuspension_map_ofSubcomplexι]
      exact E.map_homMk_eq_zero_of_forall_eq_basepoint n _ fun _ ↦ rfl)
    fun _ _ g hg ↦ exists_reducedSuspension_map_ofSubcomplexι_comp_eq X A hA g hg
    ).exact_toComposableArrows

/-- **Exactness at `Eⁿ(A)`.** For a CW pair `(X, A)` the sequence `Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X/A)` is
exact, where the second map is the suspension isomorphism `Eⁿ(A) ≅ Eⁿ⁺¹(ΣA)` followed by the map
induced by the connecting morphism `X/A ⟶ ΣA`. -/
theorem exact_suspensionIso_hom_app_comp_map_pairConnecting
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    (ComposableArrows.mk₂ ((E.E n).map (ofSubcomplexι X A hA).op)
      ((E.suspensionIso n).hom.app (op (ofSubcomplex X A hA)) ≫
        (E.E (n + 1)).map (pairConnecting X A hA).op)).Exact := by
  have e : ComposableArrows.mk₂ ((E.E n).map (ofSubcomplexι X A hA).op)
        ((E.suspensionIso n).hom.app (op (ofSubcomplex X A hA)) ≫
          (E.E (n + 1)).map (pairConnecting X A hA).op) ≅
      ComposableArrows.mk₂ ((E.E (n + 1)).map (reducedSuspension.map (ofSubcomplexι X A hA)).op)
        ((E.E (n + 1)).map (pairConnecting X A hA).op) :=
    ComposableArrows.isoMk₂ ((E.suspensionIso n).app (op (ofCWComplex X)))
      ((E.suspensionIso n).app (op (ofSubcomplex X A hA))) (Iso.refl _)
      ((E.suspensionIso n).hom.naturality (ofSubcomplexι X A hA).op) (Category.comp_id _)
  exact (ComposableArrows.exact_iff_of_iso e).2 (E.exact_map_pairConnecting (n + 1) X A hA)

variable {X}

/-- **The Mayer–Vietoris sequence of two pairs with the same quotient.** Let `(Y, K)` and `(X, B)`
be CW pairs, and let `g : Y ⟶ X`, `s : K ⟶ B` and `q : Y/K ⟶ X/B` be based maps which commute
with the inclusions and the collapse maps. If `q` is an isomorphism in the pointed homotopy
category, then `Eⁿ(X) → Eⁿ(Y) ⊞ Eⁿ(B) → Eⁿ(K)` is exact, with maps
`x ↦ (g^* x, x|B)` and `(y, b) ↦ y|K - s^* b`. -/
private theorem exact_shortComplex'_of_isIso {Y : BasedTopologicalSpace.{u}} [T2Space Y.carrier]
    [CWComplex (univ : Set Y.carrier)] [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)]
    {B : CWComplex.Subcomplex (univ : Set X.carrier)} {hB : X.basepoint ∈ B}
    {K : CWComplex.Subcomplex (univ : Set Y.carrier)} {hK : Y.basepoint ∈ K}
    {g : Y ⟶ X} {s : ofSubset Y K hK ⟶ ofSubset X B hB}
    {q : BasedTopologicalSpace.pairQuotient Y K ⟶ BasedTopologicalSpace.pairQuotient X B}
    (hs : ofSubsetι Y hK ≫ g = s ≫ ofSubsetι X hB)
    (hq : BasedTopologicalSpace.pairQuotientπ Y hK ≫ q =
      g ≫ BasedTopologicalSpace.pairQuotientπ X hB)
    [IsIso (homMk q : pairQuotient Y K ⟶ pairQuotient X B)]
    (sq : CommSq ((E.E n).map (homMk g : ofCWComplex Y ⟶ ofCWComplex X).op)
      ((E.E n).map (ofSubcomplexι X B hB).op) ((E.E n).map (ofSubcomplexι Y K hK).op)
      ((E.E n).map (homMk s : ofSubcomplex Y K hK ⟶ ofSubcomplex X B hB).op)) :
    sq.shortComplex'.Exact := by
  -- The connecting morphism `Eⁿ(A) → Eⁿ⁺¹(ΣA) → Eⁿ⁺¹(X/A)` of a pair.
  have hδ : (E.suspensionIso n).hom.app (op (ofSubcomplex X B hB)) ≫
      (E.E (n + 1)).map (pairConnecting X B hB).op ≫
        (E.E (n + 1)).map (homMk q : pairQuotient Y K ⟶ pairQuotient X B).op =
      (E.E n).map (homMk s : ofSubcomplex Y K hK ⟶ ofSubcomplex X B hB).op ≫
        (E.suspensionIso n).hom.app (op (ofSubcomplex Y K hK)) ≫
          (E.E (n + 1)).map (pairConnecting Y K hK).op := by
    rw [← Functor.map_comp, ← op_comp, homMk_comp_pairConnecting Y K hK hs hq, op_comp,
      Functor.map_comp]
    exact ((E.suspensionIso n).hom.naturality_assoc _ _).symm
  have h₁ := (E.exact_pairQuotient n X B hB).toIsComplex.zero 0
  have h₂ := (E.exact_suspensionIso_hom_app_comp_map_pairConnecting n X B hB).exact 0
  have h₃ := (E.exact_pairQuotient n Y K hK).exact 0
  have h₄ := (E.exact_suspensionIso_hom_app_comp_map_pairConnecting n Y K hK).toIsComplex.zero 0
  refine CommSq.exact_shortComplex'_of_epi_of_mono
    (α := (E.E n).map (homMk q : pairQuotient Y K ⟶ pairQuotient X B).op)
    (δ := (E.E (n + 1)).map (homMk q : pairQuotient Y K ⟶ pairQuotient X B).op)
    h₁ h₂ h₃ h₄ ?_ sq ?_
  · -- `Eⁿ` applied to the square of the collapse maps.
    have h : (homMk g : ofCWComplex Y ⟶ ofCWComplex X) ≫ pairQuotientπ X B hB =
        pairQuotientπ Y K hK ≫ homMk q :=
      (homMk_comp _ _).symm.trans ((congrArg homMk hq.symm).trans (homMk_comp _ _))
    exact ((E.E n).map_comp _ _).symm.trans <| (congrArg (fun f ↦ (E.E n).map f.op) h).trans
      ((E.E n).map_comp _ _)
  · simpa using hδ

/-- **The Mayer–Vietoris sequence of two pairs with the same complement.** Let `(Y, K)` and `(X, B)`
be CW pairs, and let `g : Y ⟶ X` be a closed based map which restricts to `s : K ⟶ B` and to a
bijection from `Y \ K` to `X \ B`. Then `Eⁿ(X) → Eⁿ(Y) ⊞ Eⁿ(B) → Eⁿ(K)` is exact, with maps
`x ↦ (g^* x, x|B)` and `(y, b) ↦ y|K - s^* b`. -/
theorem exact_shortComplex'_of_bijOn {Y : BasedTopologicalSpace.{u}} [T2Space Y.carrier]
    [CWComplex (univ : Set Y.carrier)] [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)]
    {B : CWComplex.Subcomplex (univ : Set X.carrier)} {hB : X.basepoint ∈ B}
    {K : CWComplex.Subcomplex (univ : Set Y.carrier)} {hK : Y.basepoint ∈ K}
    {g : Y ⟶ X} {s : ofSubset Y K hK ⟶ ofSubset X B hB}
    (hs : ofSubsetι Y hK ≫ g = s ≫ ofSubsetι X hB) (hKB : MapsTo g.toContinuousMap K B)
    (hg : IsClosedMap g.toContinuousMap)
    (hb : BijOn g.toContinuousMap (K : Set Y.carrier)ᶜ (B : Set X.carrier)ᶜ)
    (sq : CommSq ((E.E n).map (homMk g : ofCWComplex Y ⟶ ofCWComplex X).op)
      ((E.E n).map (ofSubcomplexι X B hB).op) ((E.E n).map (ofSubcomplexι Y K hK).op)
      ((E.E n).map (homMk s : ofSubcomplex Y K hK ⟶ ofSubcomplex X B hB).op)) :
    sq.shortComplex'.Exact := by
  let q := BasedTopologicalSpace.pairQuotientMap g hKB
  have : IsIso (homMk q : pairQuotient Y K ⟶ pairQuotient X B) := by
    let e : pairQuotient Y K ≅ pairQuotient X B := isoOfHomeo
      (BasedTopologicalSpace.isHomeomorph_pairQuotientMap hKB hg B.closed hb).homeomorph
      q.map_basepoint
    have he : e.hom = homMk q := isoOfHomeo_hom _ _
    exact he ▸ e.isIso_hom
  exact E.exact_shortComplex'_of_isIso n hs
    (BasedTopologicalSpace.pairQuotientπ_comp_pairQuotientMap g hKB hK hB) sq

/-- **The Mayer–Vietoris sequence of a CW complex covered by two subcomplexes.** Let `X = A ∪ B`
with subcomplexes `A` and `B` which contain the basepoint. Then `Eⁿ(X) → Eⁿ(A) ⊞ Eⁿ(B) → Eⁿ(A ∩ B)`
is exact, with maps `x ↦ (x|A, x|B)` and `(a, b) ↦ a|(A ∩ B) - b|(A ∩ B)`. -/
theorem exact_shortComplex'_of_sup_eq_top {A B : CWComplex.Subcomplex (univ : Set X.carrier)}
    (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B) (hAB : A ⊔ B = ⊤)
    (sq : CommSq ((E.E n).map (ofSubcomplexι X A hA).op) ((E.E n).map (ofSubcomplexι X B hB).op)
      ((E.E n).map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left).op)
      ((E.E n).map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right).op)) :
    sq.shortComplex'.Exact := by
  -- The CW pair `(A, A ∩ B)`.
  let Y := ofSubset X (A : Set X.carrier) hA
  let _ : T2Space Y.carrier := inferInstanceAs (T2Space (A : Set X.carrier))
  let _ : CWComplex (univ : Set Y.carrier) := cwComplexUniv (A : Set X.carrier)
  have _ : Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1) :=
    ⟨BasedTopologicalSpace.ofSubset_basepoint_mem_skeletonLT X hX.out A hA⟩
  obtain ⟨K, hK⟩ : ∃ K : CWComplex.Subcomplex (univ : Set Y.carrier),
      (K : Set Y.carrier) = Subtype.val ⁻¹' (B : Set X.carrier) := by
    obtain ⟨K, hK⟩ := exists_subcomplex_univ_coe_eq_preimage_val (A : Set X.carrier)
      (Subcomplex.ofLE (inf_le_left : A ⊓ B ≤ A))
    exact ⟨K, hK.trans (by ext x; simp)⟩
  have hKY : Y.basepoint ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact hB
  obtain ⟨s, i, hs, hi₁, hi₂⟩ := exists_iso_ofSubset (X := X) hA hB hK hKY
    (isPointedCW_of_cwComplex Y Fact.out) (isPointedCW_ofSubset X hX.out B hB)
    (isPointedCW_ofSubset X hX.out (A ⊓ B) ⟨hA, hB⟩) (isPointedCW_ofSubset Y Fact.out K hKY)
  have hgv : ⇑(ofSubsetι X hA).toContinuousMap = Subtype.val :=
    funext fun x ↦ ofSubsetι_apply X hA x
  have hAB' (x : X.carrier) : x ∈ A ∨ x ∈ B :=
    Subcomplex.mem_sup.1 (hAB ▸ Subcomplex.mem_top.2 (mem_univ x))
  have sq' : CommSq ((E.E n).map (homMk (ofSubsetι X hA) : ofCWComplex Y ⟶ ofCWComplex X).op)
      ((E.E n).map (ofSubcomplexι X B hB).op) ((E.E n).map (ofSubcomplexι Y K hKY).op)
      ((E.E n).map (homMk s : ofSubcomplex Y K hKY ⟶ ofSubcomplex X B hB).op) :=
    ((CommSq.mk <| (homMk_comp _ _).symm.trans <|
      (congrArg homMk hs).trans (homMk_comp _ _)).op.flip.map (E.E n))
  -- The inclusion `A ⟶ X` induces a homeomorphism `A/(A ∩ B) ⟶ X/B`.
  have key := E.exact_shortComplex'_of_bijOn n hs (by rw [hgv]; exact hK.subset)
    (by rw [hgv]; exact A.closed.isClosedMap_subtypeVal) (by
      rw [hgv]
      exact ⟨fun y hy h ↦ hy (hK.superset h), Subtype.val_injective.injOn, fun x hx ↦
        ⟨⟨x, (hAB' x).resolve_right hx⟩, fun h ↦ hx (hK.subset h), rfl⟩⟩) sq'
  refine CommSq.exact_shortComplex'_of_comp_iso ((E.E n).mapIso i.op) key sq ?_ ?_
  · exact ((E.E n).map_comp _ _).symm.trans <| congrArg (fun f ↦ (E.E n).map f.op) hi₁
  · exact ((E.E n).map_comp _ _).symm.trans <| congrArg (fun f ↦ (E.E n).map f.op) hi₂

/-- **The Mayer–Vietoris property.** Let `X = A ∪ B` with subcomplexes `A` and `B` which contain the
basepoint. Classes in `Eⁿ(A)` and `Eⁿ(B)` with the same restriction to `A ∩ B` are the restrictions
of a class in `Eⁿ(X)`. -/
theorem exists_map_eq_of_sup_eq_top (E : ReducedCohomologyTheory.{u} AddCommGrpCat.{w}) (n : ℤ)
    (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
    [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
    {A B : CWComplex.Subcomplex (univ : Set X.carrier)} (hA : X.basepoint ∈ A)
    (hB : X.basepoint ∈ B) (hAB : A ⊔ B = ⊤) (a : (E.E n).obj (op (ofSubcomplex X A hA)))
    (b : (E.E n).obj (op (ofSubcomplex X B hB)))
    (h : (E.E n).map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left).op a =
      (E.E n).map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right).op b) :
    ∃ x : (E.E n).obj (op (ofCWComplex X)), (E.E n).map (ofSubcomplexι X A hA).op x = a ∧
      (E.E n).map (ofSubcomplexι X B hB).op x = b := by
  have sq := ((CommSq.mk <| (ofSubcomplexHomOfLE_comp_ofSubcomplexι X (A := A ⊓ B) ⟨hA, hB⟩
    inf_le_left).trans (ofSubcomplexHomOfLE_comp_ofSubcomplexι X (A := A ⊓ B) ⟨hA, hB⟩
      inf_le_right).symm).op.flip.map (E.E n))
  exact CommSq.exists_eq_of_exact_shortComplex'
    (E.exact_shortComplex'_of_sup_eq_top n hA hB hAB sq) a b h

end TauCeti.ReducedCohomologyTheory
