/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Classification
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Milnor's classifying space of a product of groups

Let `G` and `H` be topological groups. A numerable principal `(G × H)`-bundle is the fibre product
of its extensions along the two projections, and this identifies the isomorphism classes of
numerable principal `(G × H)`-bundles over a space with the pairs of isomorphism classes of
numerable principal `G`-bundles and `H`-bundles
(`TauCeti.NumerablePrincipalBundle.prodClassEquiv`). By the classification of numerable principal
bundles, the two projections therefore induce a homotopy equivalence `B(G × H) ≃ BG × BH`
(`TauCeti.MilnorClassifyingSpace.prodHomotopyEquiv`), without any hypothesis on the topologies of
`G` and `H`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§10–13.
-/

public noncomputable section

open Bundle ContinuousMap Function MulOpposite

universe u v w

namespace TauCeti

variable {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

open PrincipalBundle

namespace NumerablePrincipalBundle

variable {X : Type w} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fibre product of a numerable principal `G`-bundle and a numerable principal `H`-bundle. -/
def prod (P : NumerablePrincipalBundle G X) (Q : NumerablePrincipalBundle H X) :
    NumerablePrincipalBundle (G × H) X where
  Fiber := FiberProd P.Fiber Q.Fiber
  isNumerable := P.isNumerable.fiberProd Q.isNumerable

/-- The fibre product of isomorphism classes of numerable principal bundles. -/
def prodClass : IsoClass G X → IsoClass H X → IsoClass (G × H) X :=
  IsoClass.lift (fun P ↦ IsoClass.lift (fun Q ↦ (P.prod Q).toClass)
    fun _ _ φ ↦ toClass_eq_iff.2 ⟨.fiberProd (.refl G P.Fiber) φ⟩) fun P P' ψ ↦ funext fun d ↦ by
      obtain ⟨Q, rfl⟩ := toClass_surjective d
      rw [IsoClass.lift_toClass, IsoClass.lift_toClass, toClass_eq_iff]
      exact ⟨ψ.fiberProd (.refl H Q.Fiber)⟩

/-- The fibre product of the classes of `P` and `Q` is the class of the fibre product. -/
@[simp]
theorem prodClass_toClass (P : NumerablePrincipalBundle G X) (Q : NumerablePrincipalBundle H X) :
    prodClass P.toClass Q.toClass = (P.prod Q).toClass := by
  rw [prodClass, IsoClass.lift_toClass, IsoClass.lift_toClass]

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- The extension of a fibre product along the first projection is the first factor. -/
@[simp]
theorem extendClass_fst_prodClass (c : IsoClass G X) (d : IsoClass H X) :
    extendClass (.fst G H) (prodClass c d) = c := by
  obtain ⟨P, rfl⟩ := toClass_surjective c
  obtain ⟨Q, rfl⟩ := toClass_surjective d
  rw [prodClass_toClass, extendClass_toClass, toClass_eq_iff]
  exact ⟨FiberProd.extendFstEquiv P.Fiber Q.Fiber⟩

/-- The extension of a fibre product along the second projection is the second factor. -/
@[simp]
theorem extendClass_snd_prodClass (c : IsoClass G X) (d : IsoClass H X) :
    extendClass (.snd G H) (prodClass c d) = d := by
  obtain ⟨P, rfl⟩ := toClass_surjective c
  obtain ⟨Q, rfl⟩ := toClass_surjective d
  rw [prodClass_toClass, extendClass_toClass, toClass_eq_iff]
  exact ⟨FiberProd.extendSndEquiv P.Fiber Q.Fiber⟩

/-- A numerable principal `(G × H)`-bundle is the fibre product of its extensions along the two
projections. -/
@[simp]
theorem prodClass_extendClass (c : IsoClass (G × H) X) :
    prodClass (extendClass (.fst G H) c) (extendClass (.snd G H) c) = c := by
  obtain ⟨P, rfl⟩ := toClass_surjective c
  rw [extendClass_toClass, extendClass_toClass, prodClass_toClass, toClass_eq_iff]
  exact ⟨(FiberProd.equivFiberProdExtend P.Fiber).symm⟩

variable (G H X) in
/-- **Numerable principal `(G × H)`-bundles are pairs of a numerable principal `G`-bundle and a
numerable principal `H`-bundle**, up to isomorphism: the bijection sends a class to its extensions
along the two projections, and its inverse is the fibre product. -/
def prodClassEquiv : IsoClass (G × H) X ≃ IsoClass G X × IsoClass H X where
  toFun c := (extendClass (.fst G H) c, extendClass (.snd G H) c)
  invFun c := prodClass c.1 c.2
  left_inv := prodClass_extendClass
  right_inv _ := Prod.ext (extendClass_fst_prodClass _ _) (extendClass_snd_prodClass _ _)

/-- The bijection `prodClassEquiv` sends a class to its extensions along the two projections. -/
@[simp]
theorem prodClassEquiv_apply (c : IsoClass (G × H) X) :
    prodClassEquiv G H X c = (extendClass (.fst G H) c, extendClass (.snd G H) c) :=
  (rfl)

/-- The inverse of `prodClassEquiv` is the fibre product. -/
@[simp]
theorem prodClassEquiv_symm_apply (c : IsoClass G X × IsoClass H X) :
    (prodClassEquiv G H X).symm c = prodClass c.1 c.2 :=
  (rfl)

/-- Pullback commutes with the fibre product on isomorphism classes. -/
theorem pullbackClass_prodClass (f : C(Y, X)) (c : IsoClass G X) (d : IsoClass H X) :
    pullbackClass f (prodClass c d) = prodClass (pullbackClass f c) (pullbackClass f d) := by
  rw [← prodClass_extendClass (pullbackClass f _), extendClass_pullbackClass,
    extendClass_pullbackClass, extendClass_fst_prodClass, extendClass_snd_prodClass]

end NumerablePrincipalBundle

namespace MilnorClassifyingSpace

variable (G H)

/-- The map `B(G × H) → BG × BH` induced by the two projections. -/
def toProd :
    C(MilnorClassifyingSpace (G × H), MilnorClassifyingSpace G × MilnorClassifyingSpace H) :=
  (ContinuousMonoidHom.fst G H).milnorClassifyingSpaceMap.prodMk
    (ContinuousMonoidHom.snd G H).milnorClassifyingSpaceMap

/-- The components of the map `B(G × H) → BG × BH` are induced by the two projections. -/
@[simp]
theorem toProd_apply (b : MilnorClassifyingSpace (G × H)) :
    toProd G H b =
      ((ContinuousMonoidHom.fst G H).milnorClassifyingSpaceMap b,
        (ContinuousMonoidHom.snd G H).milnorClassifyingSpaceMap b) :=
  (rfl)

open NumerablePrincipalBundle

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- A classifying map `BG × BH → B(G × H)` of the fibre product of the pullbacks of the two
universal bundles is a homotopy inverse of the map induced by the projections. -/
private theorem exists_homotopyInverse :
    ∃ K : C(MilnorClassifyingSpace G × MilnorClassifyingSpace H, MilnorClassifyingSpace (G × H)),
      (K.comp (toProd G H)).Homotopic (.id _) ∧
        ((toProd G H).comp K).Homotopic (.id _) := by
  obtain ⟨K, hK⟩ := ofHomotopyClass_surjective (prodClass
    (ofHomotopyClass G (MilnorClassifyingSpace G × MilnorClassifyingSpace H) (Quotient.mk _ .fst))
    (ofHomotopyClass H (MilnorClassifyingSpace G × MilnorClassifyingSpace H) (Quotient.mk _ .snd)))
  induction K using Quotient.inductionOn with | h K
  refine ⟨K, Quotient.exact (ofHomotopyClass_injective _ _ ?_),
    Homotopic.prodMk (f₀ := (ContinuousMonoidHom.fst G H).milnorClassifyingSpaceMap.comp K)
      (g₀ := (ContinuousMonoidHom.snd G H).milnorClassifyingSpaceMap.comp K) (f₁ := .fst)
      (g₁ := .snd)
      (Quotient.exact (ofHomotopyClass_injective _ _ ?_))
      (Quotient.exact (ofHomotopyClass_injective _ _ ?_))⟩
  · rw [ofHomotopyClass_mk_comp, hK, pullbackClass_prodClass, ← ofHomotopyClass_mk_comp,
      ← ofHomotopyClass_mk_comp,
      ← prodClass_extendClass (ofHomotopyClass _ _ (Quotient.mk _ (.id _))),
      ← ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp,
      ← ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp]
    rfl
  · rw [ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp, hK, extendClass_fst_prodClass]
  · rw [ofHomotopyClass_mk_milnorClassifyingSpaceMap_comp, hK, extendClass_snd_prodClass]

/-- **Milnor's classifying space of a product**: for topological groups `G` and `H`, the map
`B(G × H) → BG × BH` induced by the two projections is a homotopy equivalence. -/
def prodHomotopyEquiv :
    MilnorClassifyingSpace (G × H) ≃ₕ MilnorClassifyingSpace G × MilnorClassifyingSpace H where
  toFun := toProd G H
  invFun := (exists_homotopyInverse G H).choose
  left_inv := (exists_homotopyInverse G H).choose_spec.1
  right_inv := (exists_homotopyInverse G H).choose_spec.2

/-- The homotopy equivalence `B(G × H) ≃ BG × BH` is induced by the two projections. -/
@[simp]
theorem prodHomotopyEquiv_toFun :
    (prodHomotopyEquiv G H).toFun = toProd G H :=
  (rfl)

end MilnorClassifyingSpace

end TauCeti
