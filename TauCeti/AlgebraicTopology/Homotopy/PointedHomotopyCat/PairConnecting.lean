/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedMappingCone
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The connecting morphism of a CW pair

Let `X` be a CW complex based at a `0`-cell and `A` a subcomplex which contains the basepoint. Since
`A` has the homotopy extension property, the reduced mapping cone of `A → X` is isomorphic to the
quotient `X/A` in the pointed homotopy category (`TauCeti.PointedHomotopyCat.coneIsoPairQuotient`).
The inverse of this isomorphism, followed by the collapse of the mapping cone onto the reduced
suspension of `A`, is the **connecting morphism** `X/A ⟶ ΣA`,
`TauCeti.PointedCWHomotopyCat.pairConnecting`. It continues the cofiber sequence `A ⟶ X ⟶ X/A`:
the composite `X ⟶ X/A ⟶ ΣA` is the class of the constant map
(`TauCeti.PointedCWHomotopyCat.pairQuotientπ_comp_pairConnecting`). The connecting morphism is
natural in the pair (`TauCeti.PointedCWHomotopyCat.homMk_comp_pairConnecting`).

The composite `X/A ⟶ ΣA ⟶ ΣX` is constant as well
(`TauCeti.PointedCWHomotopyCat.pairConnecting_comp_reducedSuspension_map_ofSubcomplexι`), and every
morphism on `ΣA` whose composite with `X/A ⟶ ΣA` is constant factors through `ΣA ⟶ ΣX`
(`TauCeti.PointedCWHomotopyCat.exists_reducedSuspension_map_ofSubcomplexι_comp_eq`). This is the
exactness of the cofiber sequence at `ΣA`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (collapsing
  contractible subcomplexes, mapping cones) and Section 4.3, the cofiber sequence.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace PointedHomotopyCat

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable {X Y Z : BasedTopologicalSpace.{u}} (f : X ⟶ Y)

private theorem quotient_map_comp_const (Z : BasedTopologicalSpace.{u}) :
    quotient.map f ≫ quotient.map ⟨.const _ Z.basepoint, rfl⟩ =
      quotient.map ⟨.const _ Z.basepoint, rfl⟩ := by
  rw [← Functor.map_comp]
  exact congrArg quotient.map <| Hom.ext <| ContinuousMap.ext fun z ↦ Hom.comp_apply _ _ z

/-- The composite `C_f ⟶ ΣX ⟶ ΣY` of the collapse and `Σf` is null-homotopic. -/
private theorem quotient_map_collapse_comp_reducedSuspension_map :
    quotient.map (collapse f ≫ BasedTopologicalSpace.reducedSuspension.map f) =
      quotient.map ⟨.const _ (BasedTopologicalSpace.reducedSuspension.obj Y).basepoint, rfl⟩ := by
  have h : quotient.map (collapse f ≫ reducedSuspensionReverse X ≫
      BasedTopologicalSpace.reducedSuspension.map f) =
        quotient.map ⟨.const _ (BasedTopologicalSpace.reducedSuspension.obj Y).basepoint, rfl⟩ := by
    rw [Functor.map_comp, ← inclConeIso_inv_comp_quotient_map_collapse,
      ← quotient_map_incl_comp_inclConeIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp]
    exact congrArg quotient.map <| Hom.ext <| ContinuousMap.ext fun z ↦
      (Hom.comp_apply _ _ z).trans (collapse_incl _ z)
  rw [← reducedSuspension_map_comp_reducedSuspensionReverse, ← Category.assoc,
    Functor.map_comp] at h
  rw [← Category.comp_id (_ ≫ _), ← reducedSuspensionReverse_comp_reducedSuspensionReverse,
    ← Category.assoc, Functor.map_comp, Functor.map_comp, h, ← Functor.map_comp]
  exact congrArg quotient.map <| Hom.ext <| ContinuousMap.ext fun z ↦
    (Hom.comp_apply _ _ z).trans (reducedSuspensionReverse Y).map_basepoint

/-- A based map on `ΣX` whose composite with the collapse `C_f ⟶ ΣX` is null-homotopic factors up
to pointed homotopy through `Σf`. -/
private theorem exists_quotient_map_reducedSuspension_map_comp_eq
    (k : BasedTopologicalSpace.reducedSuspension.obj X ⟶ Z)
    (hk : quotient.map (collapse f ≫ k) = quotient.map ⟨.const _ Z.basepoint, rfl⟩) :
    ∃ d : BasedTopologicalSpace.reducedSuspension.obj Y ⟶ Z,
      quotient.map (BasedTopologicalSpace.reducedSuspension.map f ≫ d) = quotient.map k := by
  -- As a map on the cone of `Y ⟶ C_f`, `k` is constant on `C_f`, so it factors through the
  -- collapse.
  have h₀ : quotient.map (incl (incl f) ≫ inclConeCollapse f ≫ k) =
      quotient.map ⟨.const _ Z.basepoint, rfl⟩ := by
    rwa [← Category.assoc, comp_eq_hom_comp (incl (incl f)), inclConeCollapse_comp_incl]
  obtain ⟨d, hd⟩ := (exists_homotopicRel_comp_collapse_iff (incl f) (inclConeCollapse f ≫ k)).2
    ((quotient_map_eq_iff _ _).1 h₀)
  have h : quotient.map (inclConeCollapse f ≫ k) = quotient.map (collapse (incl f) ≫ d) :=
    (quotient_map_eq_iff _ _).2 hd
  refine ⟨reducedSuspensionReverse Y ≫ d, ?_⟩
  rw [reducedSuspension_map_comp_reducedSuspensionReverse_assoc, ← Category.assoc,
    Functor.map_comp, ← inclConeIso_inv_comp_quotient_map_collapse, Category.assoc,
    ← Functor.map_comp, ← h, Functor.map_comp, ← inclConeIso_hom, Iso.inv_hom_id_assoc]

end PointedHomotopyCat

namespace PointedCWHomotopyCat

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)

/-- The **connecting morphism** `X/A ⟶ ΣA` of a CW pair. -/
def pairConnecting : pairQuotient X A ⟶ reducedSuspension.obj (ofSubcomplex X A hA) :=
  ObjectProperty.homMk
    ((PointedHomotopyCat.coneIsoPairQuotient X hA A.hasHomotopyExtensionProperty_of_univ).inv ≫
      PointedHomotopyCat.quotient.map (collapse (ofSubsetι X hA)))

/-- The connecting morphism is characterized by its composite with the collapse `C_i → X/A` of the
cone, which is the collapse `C_i → ΣA` of `X`. -/
@[reassoc (attr := simp)]
theorem quotient_map_toPairQuotient_comp_pairConnecting_hom :
    PointedHomotopyCat.quotient.map (toPairQuotient X hA) ≫ (pairConnecting X A hA).hom =
      PointedHomotopyCat.quotient.map (collapse (ofSubsetι X hA)) := by
  rw [← PointedHomotopyCat.coneIsoPairQuotient_hom X hA A.hasHomotopyExtensionProperty_of_univ]
  exact Iso.hom_inv_id_assoc _ _

/-- The composite `X ⟶ X/A ⟶ ΣA` of the cofiber sequence of a CW pair is the class of the
basepoint-constant map. -/
@[reassoc]
theorem pairQuotientπ_comp_pairConnecting :
    pairQuotientπ X A hA ≫ pairConnecting X A hA =
      homMk ⟨ContinuousMap.const _ (BasedTopologicalSpace.reducedSuspension.obj
        (ofSubset X A hA)).basepoint, rfl⟩ := by
  refine ObjectProperty.hom_ext _ ?_
  have h : PointedHomotopyCat.quotient.map (BasedTopologicalSpace.pairQuotientπ X hA) =
      PointedHomotopyCat.quotient.map (incl (ofSubsetι X hA)) ≫
        PointedHomotopyCat.quotient.map (toPairQuotient X hA) := by
    rw [← PointedHomotopyCat.quotient.map_comp, comp_eq_hom_comp, toPairQuotient_comp_incl]
  refine (congrArg (· ≫ (pairConnecting X A hA).hom) h).trans ?_
  rw [Category.assoc, quotient_map_toPairQuotient_comp_pairConnecting_hom]
  refine (PointedHomotopyCat.quotient.map_comp _ _).symm.trans (congrArg _ ?_)
  exact Hom.ext <| ContinuousMap.ext fun x ↦ (Hom.comp_apply _ _ x).trans (collapse_incl _ x)

/-- **Naturality of the connecting morphism.** Let `g : X ⟶ Y`, `s : A ⟶ B` and `q : X/A ⟶ Y/B` be
based maps which commute with the inclusions and the collapse maps of the CW pairs `(X, A)` and
`(Y, B)`. Then the connecting morphisms commute with `q` and `Σs`. -/
@[reassoc]
theorem homMk_comp_pairConnecting {Y : BasedTopologicalSpace.{u}} [T2Space Y.carrier]
    [CWComplex (univ : Set Y.carrier)] [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)]
    {B : CWComplex.Subcomplex (univ : Set Y.carrier)} {hB : Y.basepoint ∈ B} {g : X ⟶ Y}
    {s : ofSubset X A hA ⟶ ofSubset Y B hB}
    {q : BasedTopologicalSpace.pairQuotient X A ⟶ BasedTopologicalSpace.pairQuotient Y B}
    (hs : ofSubsetι X hA ≫ g = s ≫ ofSubsetι Y hB)
    (hq : BasedTopologicalSpace.pairQuotientπ X hA ≫ q =
      g ≫ BasedTopologicalSpace.pairQuotientπ Y hB) :
    (homMk q : pairQuotient X A ⟶ pairQuotient Y B) ≫ pairConnecting Y B hB =
      pairConnecting X A hA ≫ reducedSuspension.map (homMk s) := by
  let σ : Arrow.mk (ofSubsetι X hA) ⟶ Arrow.mk (ofSubsetι Y hB) := Arrow.homMk s g hs.symm
  have h₁ : toPairQuotient X hA ≫ q = map σ ≫ toPairQuotient Y hB := by
    refine hom_ext _ (fun x ↦ ?_) fun p ↦ ?_
    · have h := DFunLike.congr_fun (F := Hom X (BasedTopologicalSpace.pairQuotient Y B)) hq x
      have hσ : map σ (incl (ofSubsetι X hA) x) = incl _ (DFunLike.coe (F := Hom X Y) g x) :=
        map_incl σ x
      simpa [comp_eq_hom_comp, hσ] using h
    · have hσ : map σ (line (ofSubsetι X hA) p) =
          line _ (p.1, DFunLike.coe (F := Hom (ofSubset X A hA) (ofSubset Y B hB)) s p.2) :=
        map_line σ p
      simpa [comp_eq_hom_comp, hσ] using q.map_basepoint
  have h₂ : collapse (ofSubsetι X hA) ≫ BasedTopologicalSpace.reducedSuspension.map s =
      map σ ≫ collapse (ofSubsetι Y hB) := by
    simpa [σ] using (collapseNatTrans.naturality σ).symm
  refine ObjectProperty.hom_ext _ ((cancel_epi (PointedHomotopyCat.coneIsoPairQuotient X hA
    A.hasHomotopyExtensionProperty_of_univ).hom).1 ?_)
  rw [PointedHomotopyCat.coneIsoPairQuotient_hom]
  have h₃ := congrArg PointedHomotopyCat.quotient.map h₁
  have h₄ := congrArg PointedHomotopyCat.quotient.map h₂
  rw [Functor.map_comp, Functor.map_comp] at h₃ h₄
  have hX := quotient_map_toPairQuotient_comp_pairConnecting_hom X A hA
  have hY := quotient_map_toPairQuotient_comp_pairConnecting_hom Y B hB
  refine (Category.assoc _ _ _).symm.trans <| .trans ?_ (Category.assoc _ _ _)
  refine (congrArg (· ≫ (pairConnecting Y B hB).hom) h₃).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) hY).trans <| h₄.symm.trans ?_
  exact congrArg (· ≫ PointedHomotopyCat.quotient.map
    (BasedTopologicalSpace.reducedSuspension.map s)) hX.symm

/-- The composite `X/A ⟶ ΣA ⟶ ΣX` is the class of the basepoint-constant map. -/
@[reassoc]
theorem pairConnecting_comp_reducedSuspension_map_ofSubcomplexι :
    pairConnecting X A hA ≫ reducedSuspension.map (ofSubcomplexι X A hA) =
      homMk ⟨ContinuousMap.const _ (BasedTopologicalSpace.reducedSuspension.obj X).basepoint,
        rfl⟩ := by
  refine ObjectProperty.hom_ext _ ((cancel_epi (PointedHomotopyCat.coneIsoPairQuotient X hA
    A.hasHomotopyExtensionProperty_of_univ).hom).1 ?_)
  rw [PointedHomotopyCat.coneIsoPairQuotient_hom]
  refine (Category.assoc _ _ _).symm.trans <| (congrArg
    (· ≫ PointedHomotopyCat.quotient.map (BasedTopologicalSpace.reducedSuspension.map _))
    (quotient_map_toPairQuotient_comp_pairConnecting_hom X A hA)).trans ?_
  refine (PointedHomotopyCat.quotient.map_comp _ _).symm.trans <|
    (PointedHomotopyCat.quotient_map_collapse_comp_reducedSuspension_map _).trans ?_
  exact (PointedHomotopyCat.quotient_map_comp_const _ _).symm

/-- **The cofiber sequence at `ΣA`.** A morphism on `ΣA` whose composite with the connecting
morphism `X/A ⟶ ΣA` is constant factors through `ΣA ⟶ ΣX`. -/
theorem exists_reducedSuspension_map_ofSubcomplexι_comp_eq {Z : BasedTopologicalSpace.{u}}
    {hZ : isPointedCW Z} (h : reducedSuspension.obj (ofSubcomplex X A hA) ⟶ of Z hZ)
    (hh : pairConnecting X A hA ≫ h = homMk ⟨ContinuousMap.const _ Z.basepoint, rfl⟩) :
    ∃ d : reducedSuspension.obj (ofCWComplex X) ⟶ of Z hZ,
      reducedSuspension.map (ofSubcomplexι X A hA) ≫ d = h := by
  obtain ⟨k, rfl⟩ : ∃ k : BasedTopologicalSpace.reducedSuspension.obj (ofSubset X A hA) ⟶ Z,
      homMk k = h := homMk_surjective h
  have hk : PointedHomotopyCat.quotient.map (collapse (ofSubsetι X hA) ≫ k) =
      PointedHomotopyCat.quotient.map ⟨.const _ Z.basepoint, rfl⟩ := by
    rw [Functor.map_comp, ← quotient_map_toPairQuotient_comp_pairConnecting_hom]
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (ObjectProperty.hom_ext_iff.1 hh)).trans
      (PointedHomotopyCat.quotient_map_comp_const _ Z)
  obtain ⟨d, hd⟩ := PointedHomotopyCat.exists_quotient_map_reducedSuspension_map_comp_eq _ k hk
  exact ⟨homMk d, ObjectProperty.hom_ext _
    ((PointedHomotopyCat.quotient.map_comp _ _).symm.trans hd)⟩

end PointedCWHomotopyCat

end TauCeti
