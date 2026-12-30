/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.FiberBundle.Principal.Numerable
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.FiberBundle.Associated.Basic
import TauCeti.Topology.FiberBundle.Associated.Section
import TauCeti.Topology.FiberBundle.Principal.Equivariant
import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial

/-!
# Homotopy invariance of numerable principal bundles

Let `G` be a topological group and `P`, `Q` numerable principal `G`-bundles over `X × [0, 1]`,
where `X` is any space. Every equivalence of principal bundles between their restrictions to
`X × {0}` extends to an equivalence `P ≃ Q`
(`TauCeti.PrincipalBundle.IsNumerable.exists_equiv_pullback_eq`). Hence the pullbacks of a numerable
principal bundle along homotopic maps are equivalent
(`TauCeti.PrincipalBundle.IsNumerable.nonempty_equiv_pullback`), and a numerable principal bundle
over a contractible space is trivial
(`TauCeti.PrincipalBundle.IsNumerable.nonempty_globalTrivialization`). No condition on `X`, on the
base of the bundle or on `G` is needed.

## Implementation notes

The equivalences `ψ : P ≃ Q` correspond to the sections of a bundle associated with the principal
`(G × G)`-bundle `P ×_B Q`: its model fibre is `G`, on which `(g, h)` acts by `x ↦ h x g⁻¹`, and
`ψ` corresponds to the function `(p, q) ↦ u` with `ψ p = q • u`. A bundle associated with a
numerable principal bundle has a numerable trivializing cover, so by Dold's theorem it is a
Hurewicz fibration (`TauCeti.PrincipalBundle.IsNumerable.isHurewiczFibration_associatedBundle`),
and its sections over `X × {0}` extend over `X × [0, 1]`.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963), 223–255.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §9 (homotopy invariance, by another proof).
-/

public section

open Bundle Function MulOpposite Set Topology unitInterval

universe w

namespace TauCeti.PrincipalBundle

section Fibration

variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- **The projection of a numerable bundle is a Hurewicz fibration.** -/
theorem IsNumerable.isHurewiczFibration_proj (h : IsNumerable G P) :
    IsHurewiczFibration.{w} (π G P) := by
  obtain ⟨ρ, e, -, hρ⟩ := isNumerable_iff.1 h
  exact isHurewiczFibration_of_isSubordinate_trivialization e hρ

variable [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P]

variable (F) in
/-- **The bundles associated with a numerable principal bundle are Hurewicz fibrations.** -/
theorem IsNumerable.isHurewiczFibration_associatedBundle [ContinuousInv G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (h : IsNumerable G P) :
    IsHurewiczFibration.{w} (π F (AssociatedBundle G P F)) := by
  obtain ⟨ρ, e, -, hρ⟩ := isNumerable_iff.1 h
  have := nonempty_fiber_of_nonempty G P
  let e' (n : ℕ) : Trivialization F (π F (AssociatedBundle G P F)) :=
    AssociatedBundle.trivializationOfSection F (fun b ↦ (e n).symm b 1) (e n).open_baseSet
      fun b hb ↦ ((e n).continuousAt_totalSpaceMk_symm hb 1).continuousWithinAt
  exact isHurewiczFibration_of_isSubordinate_trivialization e' fun n ↦
    (hρ n).trans (AssociatedBundle.baseSet_trivializationOfSection ..).superset

end Fibration

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-! ### Equivalences as sections of an associated bundle -/

section EquivSection

/-- The action of `G × G` on `G` in which `(g, h)` acts by `x ↦ h * x * g⁻¹`. -/
@[instance_reducible]
private def twoSidedAction (G : Type*) [Group G] : MulAction (G × G) G where
  smul g x := g.2 * x * g.1⁻¹
  one_smul x := by simp [HSMul.hSMul]
  mul_smul g h x := by simp [HSMul.hSMul, mul_assoc]

attribute [local instance] twoSidedAction

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem twoSided_smul_def (g : G × G) (x : G) : g • x = g.2 * x * g.1⁻¹ := rfl

private theorem continuousSMul_twoSided : ContinuousSMul (G × G) G :=
  ⟨(continuous_fst.snd.mul continuous_snd).mul continuous_fst.fst.inv⟩

attribute [local instance] continuousSMul_twoSided

variable (G P Q) in
/-- The bundle whose sections are the equivalences from `P` to `Q`. -/
private abbrev EquivBundle : B → Type _ := AssociatedBundle (G × G) (FiberProd P Q) G

/-- A continuous section of the bundle of equivalences defines an equivalence. -/
private theorem exists_equiv_of_section (S : ∀ b, EquivBundle G P Q b)
    (hS : Continuous fun b ↦ (⟨b, S b⟩ : TotalSpace G (EquivBundle G P Q))) :
    ∃ ψ : PrincipalBundle.Equiv G P Q, ∀ b (p : P b) (q : Q b) (g : G),
      AssociatedBundle.mk (G × G) (FiberProd.mk p q) g = S b → ψ.toEquiv b p = op g • q := by
  have := nonempty_fiber_of_nonempty G Q
  set u := AssociatedBundle.sectionFunction S
  have hu : Continuous u := AssociatedBundle.continuous_sectionFunction S hS
  have hsmul {b : B} (p : P b) (q : Q b) (g h : G) :
      u ⟨b, FiberProd.mk (op g • p) (op h • q)⟩ = h⁻¹ * u ⟨b, FiberProd.mk p q⟩ * g := by
    simpa [twoSided_smul_def] using
      AssociatedBundle.sectionFunction_smul S (FiberProd.mk p q) (g, h)
  -- The point `q • u (p, q)` does not depend on `q`.
  let φ (b : B) (p : P b) : Q b :=
    op (u ⟨b, FiberProd.mk p (Classical.arbitrary (Q b))⟩) • Classical.arbitrary (Q b)
  have hφ {b : B} (p : P b) (q : Q b) : φ b p = op (u ⟨b, FiberProd.mk p q⟩) • q := by
    have h := hsmul p q 1 (division G q (Classical.arbitrary (Q b)))
    rw [op_one, one_smul, smul_division, mul_one] at h
    simp only [φ]
    rw [h, op_mul, mul_smul, op_inv, inv_smul_eq_iff.2 (smul_division (G := G) q _).symm]
  have hφG (b : B) (p : P b) (g : G) : φ b (op g • p) = op g • φ b p := by
    have h := hsmul p (Classical.arbitrary (Q b)) g 1
    rw [op_one, one_smul, inv_one, one_mul] at h
    simp only [φ]
    rw [h, op_mul, mul_smul]
  have hφc : Continuous fun p : TotalSpace G P ↦ TotalSpace.mk' G p.proj (φ p.proj p.snd) := by
    refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
    set e := trivializationAt G Q p₀.proj
    have hq : ContinuousAt (fun p : TotalSpace G P ↦ TotalSpace.mk' G p.proj (e.symm p.proj 1))
        p₀ := (e.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G Q _) 1).comp
      (FiberBundle.continuous_proj G P).continuousAt
    refine (hq.totalSpaceMk_smul (g := fun p ↦ u ⟨p.proj, FiberProd.mk p.snd (e.symm p.proj 1)⟩)
      (hu.continuousAt.comp (continuousAt_id.totalSpaceMk_fiberProdMk hq))).congr
        (.of_forall fun p ↦ ?_)
    exact congrArg (TotalSpace.mk p.proj) (hφ p.snd _).symm
  refine ⟨.ofEquivariant (fun _ ↦ MonoidHom.id G) (fun _ p ↦ p) φ (fun _ _ _ ↦ rfl) hφG
    continuous_id hφc, fun b p q g hg ↦ ?_⟩
  rw [← (AssociatedBundle.sectionFunction_eq_iff S (FiberProd.mk p q) g).2 hg, ← hφ p q]
  exact Equiv.ofEquivariant_toEquiv_apply_map _ (fun _ p ↦ p) φ _ _ _ _ p

/-- An equivalence between the pullbacks of `P` and `Q` along `f` defines a continuous family of
points of the bundle of equivalences over `f`. -/
private theorem exists_section_of_equiv {X : Type*} [TopologicalSpace X] (f : C(X, B))
    (ψ : PrincipalBundle.Equiv G ((f : X → B) *ᵖ P) ((f : X → B) *ᵖ Q)) :
    ∃ s : C(X, TotalSpace G (EquivBundle G P Q)), ∀ x (p : P (f x)) (q : Q (f x)),
      s x = ⟨f x, AssociatedBundle.mk (G × G) (FiberProd.mk p q)
        (division G q (ψ.toEquiv x p : Q (f x)))⟩ := by
  have := nonempty_fiber_of_nonempty G P
  have := nonempty_fiber_of_nonempty G Q
  let s (x : X) (p : P (f x)) (q : Q (f x)) : EquivBundle G P Q (f x) :=
    AssociatedBundle.mk (G × G) (FiberProd.mk p q) (division G q (ψ.toEquiv x p : Q (f x)))
  -- The class `[(p, q), division q (ψ p)]` does not depend on `p` and `q`.
  have hs (x : X) (p p' : P (f x)) (q q' : Q (f x)) : s x p q = s x p' q' := by
    have key (r r' : Q (f x)) (h : r' = op (division G p p') • r) :
        division G q r = division G q q' * division G q' r' * (division G p p')⁻¹ := by
      rw [h, division_smul_right, ← mul_assoc, division_mul_division, mul_inv_cancel_right]
    refine AssociatedBundle.mk_eq_mk_iff.2 ?_
    rw [FiberProd.division_mk]
    exact key _ _ <|
      (congrArg (ψ.toEquiv x) (smul_division p p')).symm.trans (ψ.map_smul x p _)
  refine ⟨⟨fun x ↦ ⟨f x, s x (Classical.arbitrary _) (Classical.arbitrary _)⟩,
    continuous_iff_continuousAt.2 fun x₀ ↦ ?_⟩, fun x p q ↦ congrArg _ (hs x _ _ _ _)⟩
  set e := trivializationAt G P (f x₀)
  set e' := trivializationAt G Q (f x₀)
  have hp : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (e.symm (f x) 1)) x₀ :=
    (e.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G P _) 1).comp
      f.continuous.continuousAt
  have hq : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x) (e'.symm (f x) 1)) x₀ :=
    (e'.continuousAt_totalSpaceMk_symm (mem_baseSet_trivializationAt G Q _) 1).comp
      f.continuous.continuousAt
  have hψ : ContinuousAt (fun x ↦ TotalSpace.mk' G (f x)
      (ψ.toEquiv x (e.symm (f x) 1) : Q (f x))) x₀ :=
    ((Pullback.continuous_lift G Q f).comp ψ.continuous_toFun).continuousAt.comp
      (f := fun x ↦ (⟨x, e.symm (f x) 1⟩ : TotalSpace G ((f : X → B) *ᵖ P)))
      ((inducing_pullbackTotalSpaceEmbedding G P f).continuousAt_iff.2 (continuousAt_id.prodMk hp))
  refine ContinuousAt.congr ?_ (.of_forall fun x ↦
    congrArg (TotalSpace.mk (f x)) (hs x (e.symm (f x) 1) _ (e'.symm (f x) 1) _))
  exact ContinuousAt.totalSpaceMk_associatedBundleMk
    (hp.totalSpaceMk_fiberProdMk hq) (hq.division hψ)

end EquivSection

/-! ### Homotopy invariance -/

variable {X : Type*} [TopologicalSpace X]

/-- **Equivalences of numerable principal bundles extend over a cylinder.** Let `P` and `Q` be
numerable principal `G`-bundles over `X × [0, 1]`, for any space `X`. Every equivalence between
their restrictions to `X × {0}` is the restriction of an equivalence from `P` to `Q`. -/
theorem IsNumerable.exists_equiv_pullback_eq {P Q : X × I → Type*}
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] (hP : IsNumerable G P) (hQ : IsNumerable G Q)
    (ψ : PrincipalBundle.Equiv G ((fun x : X ↦ (x, (0 : I))) *ᵖ P)
      ((fun x : X ↦ (x, (0 : I))) *ᵖ Q)) :
    ∃ Ψ : PrincipalBundle.Equiv G P Q, Ψ.pullback (fun x ↦ (x, 0)) = ψ := by
  have := nonempty_fiber_of_nonempty G P
  have := nonempty_fiber_of_nonempty G Q
  obtain ⟨s, hs⟩ := exists_section_of_equiv (P := P) (Q := Q) ⟨fun x : X ↦ (x, (0 : I)),
    by fun_prop⟩ ψ
  let : MulAction (G × G) G := twoSidedAction G
  have : ContinuousSMul (G × G) G := continuousSMul_twoSided
  obtain ⟨S, hS, hS₀⟩ := (((hP.fiberProd hQ).isHurewiczFibration_associatedBundle
    G).hasHomotopyLiftingProperty X).exists_section_prod_unitInterval s fun x ↦
      congrArg TotalSpace.proj (hs x (Classical.arbitrary _) (Classical.arbitrary _))
  have hS' (b : X × I) : ∃ y, S b = ⟨b, y⟩ := by
    have hb : (S b).proj = b := congrFun hS b
    generalize S b = z at hb ⊢
    subst hb
    exact ⟨z.snd, rfl⟩
  choose S' hS' using hS'
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_of_section S' (S.continuous.congr hS')
  refine ⟨Ψ, Equiv.ext fun x p ↦ ?_⟩
  let q : Q (x, 0) := Classical.arbitrary _
  have h := (hs x p q).symm.trans ((hS₀ x).symm.trans (hS' (x, 0)))
  rw [Equiv.pullback_toEquiv]
  exact (hΨ (x, 0) p q _ (TotalSpace.mk_injective (x, 0) h)).trans (smul_division q _)

/-- **Homotopy invariance of numerable principal bundles.** The pullbacks of a numerable principal
bundle along homotopic maps are equivalent. -/
theorem IsNumerable.nonempty_equiv_pullback (h : IsNumerable G P) {f₀ f₁ : C(X, B)}
    (H : f₀.Homotopic f₁) :
    Nonempty (PrincipalBundle.Equiv G ((f₀ : X → B) *ᵖ P) ((f₁ : X → B) *ᵖ P)) := by
  have := nonempty_fiber_of_nonempty G P
  obtain ⟨H⟩ := H
  let K : C(X × I, B) := H.toContinuousMap.comp .prodSwap
  let K₀ : C(X × I, B) := f₀.comp .fst
  have h₀ : ⇑K ∘ (fun x ↦ (x, 0)) = f₀ := funext H.apply_zero
  have h₁ : ⇑K ∘ (fun x ↦ (x, 1)) = f₁ := funext H.apply_one
  obtain ⟨Ψ, -⟩ := IsNumerable.exists_equiv_pullback_eq (h.pullback K₀) (h.pullback K) <|
    (Equiv.pullbackComp G P K₀ (by fun_prop)).symm.trans <|
      (Equiv.pullbackCongr G P h₀).symm.trans (Equiv.pullbackComp G P K (by fun_prop))
  exact ⟨(Equiv.pullbackComp G P K₀ (g := fun x ↦ (x, 1)) (by fun_prop)).trans <|
    (Ψ.pullback _).trans <| (Equiv.pullbackComp G P K (by fun_prop)).symm.trans
      (Equiv.pullbackCongr G P h₁)⟩

/-- **A numerable principal bundle over a contractible space is trivial.** -/
theorem IsNumerable.nonempty_globalTrivialization [ContractibleSpace B] (h : IsNumerable G P) :
    Nonempty (GlobalTrivialization G P) := by
  obtain ⟨b₀, hb₀⟩ := id_nullhomotopic B
  obtain ⟨ψ⟩ := h.nonempty_equiv_pullback hb₀
  obtain ⟨p₀⟩ := h.nonempty_fiber b₀
  -- The equivalence of `P` with the bundle with constant fibre `P b₀` makes `p₀` a section of `P`.
  have hp₀ : Continuous fun b ↦
      (⟨b, p₀⟩ : TotalSpace G ((ContinuousMap.const B b₀ : B → B) *ᵖ P)) :=
    Pullback.continuous_iff.2 ⟨continuous_id, continuous_const (y := (⟨b₀, p₀⟩ : TotalSpace G P))⟩
  exact ⟨.ofSection (fun b ↦ (ψ.toEquiv b).symm p₀) <|
    (Pullback.continuous_lift G P (ContinuousMap.id B)).comp (ψ.continuous_invFun.comp hp₀)⟩

end TauCeti.PrincipalBundle
