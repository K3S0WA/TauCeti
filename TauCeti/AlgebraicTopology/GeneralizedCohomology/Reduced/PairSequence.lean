/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.HomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.PairConnecting
public import TauCeti.Topology.CWComplex.Classical.ReducedMappingCone
import TauCeti.Algebra.Homology.ExactSequence
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The exact sequence of a CW pair in a reduced theory

Let `X` be a CW complex based at a `0`-cell and `A` a subcomplex which contains the basepoint. A
reduced cohomology theory has a connecting map `δ : Eⁿ(A) ⟶ Eⁿ⁺¹(X/A)`
(`TauCeti.ReducedCohomologyTheory.pairδ`), the suspension isomorphism `Eⁿ(A) ≅ Eⁿ⁺¹(ΣA)` followed by
the pullback along the connecting morphism `X/A ⟶ ΣA`. The sequence

`Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X/A) → Eⁿ⁺¹(X)`

is exact (`TauCeti.ReducedCohomologyTheory.exact_pairSequence`). In a reduced homology theory the
connecting map is `Eₙ₊₁(X/A) ⟶ Eₙ(A)`, and
`TauCeti.ReducedHomologyTheory.exact_pairSequence` is the exactness of

`Eₙ₊₁(X) → Eₙ₊₁(X/A) → Eₙ(A) → Eₙ(X) → Eₙ(X/A)`.

Exactness of `Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A)` is an axiom. It gives the exact sequence
`Eⁿ(ΣX) → Eⁿ(C_f) → Eⁿ(Y)` of the reduced mapping cone of a cellular map `f : X → Y`
(`TauCeti.ReducedCohomologyTheory.exact_mappingCone`), since `Y` is a subcomplex of `C_f` with
quotient `ΣX`. The other two terms of the sequence of a pair are the cases `i : A → X` and
`X → C_i`, whose mapping cones are `X/A` and `ΣA` up to homotopy. The map `ΣA → ΣX` which continues
the cofiber sequence is `Σi` composed with the reversal of the suspension coordinate. The reversal
is an isomorphism, so it does not affect exactness, and no sign occurs in the two sequences.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.3 (the cofiber
  sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

open PointedCWHomotopyCat BasedTopologicalSpace.reducedMappingCone

/-! ### The exact sequence of a mapping cone -/

section MappingCone

variable {X Y : BasedTopologicalSpace.{u}} [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)] [T2Space Y.carrier]
  [CWComplex (univ : Set Y.carrier)] [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)]
  {f : BasedTopologicalSpace.Hom X Y}
  (hf : ∀ n : ℕ, MapsTo f (skeletonLT (univ : Set X.carrier) n)
    (skeletonLT (univ : Set Y.carrier) n))

omit [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)] in
/-- The reduced mapping cone of a cellular map is a pointed CW complex. -/
lemma BasedTopologicalSpace.isPointedCW_reducedMappingCone
    (hf : ∀ n : ℕ, MapsTo f (skeletonLT (univ : Set X.carrier) n)
      (skeletonLT (univ : Set Y.carrier) n)) :
    BasedTopologicalSpace.isPointedCW (BasedTopologicalSpace.reducedMappingCone f) :=
  (BasedTopologicalSpace.isPointedCW_iff _).2
    ⟨inferInstance, cwComplex hf, basepoint_mem_skeletonLT_one hf⟩

omit [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)] [T2Space Y.carrier]
  [CWComplex (univ : Set Y.carrier)] [Fact (Y.basepoint ∈ skeletonLT (univ : Set Y.carrier) 1)] in
/-- `BasedTopologicalSpace.reducedMappingCone.quotientTargetHomeomorph` for the quotient of `C_f` by
a set `S` equal to the image of `Y`. -/
private lemma exists_homeomorph_pairQuotient {S : Set (BasedTopologicalSpace.reducedMappingCone
    f).carrier} (hS : S = range (incl f)) :
    ∃ e : (BasedTopologicalSpace.pairQuotient (BasedTopologicalSpace.reducedMappingCone f)
        S).carrier ≃ₜ (BasedTopologicalSpace.reducedSuspension.obj X).carrier,
      e (BasedTopologicalSpace.pairQuotient (BasedTopologicalSpace.reducedMappingCone f)
        S).basepoint = (BasedTopologicalSpace.reducedSuspension.obj X).basepoint ∧
      ∀ z, e ((TopPair.ofSubset (X := TopCat.of (BasedTopologicalSpace.reducedMappingCone
        f).carrier) S).ordinaryPairQuotientπ z) = collapse f z := by
  subst hS
  exact ⟨quotientTargetHomeomorph f, quotientTargetHomeomorph_basepoint f,
    quotientTargetHomeomorph_π f⟩

/-- **The exact sequence of a mapping cone.** For a cellular based map `f : X → Y`, the sequence
`Eⁿ(ΣX) → Eⁿ(C_f) → Eⁿ(Y)` induced by the collapse `C_f → ΣX` and the inclusion `Y → C_f` is
exact. -/
theorem ReducedCohomologyTheory.exact_mappingCone {C : Type*} [Category* C] [HasZeroMorphisms C]
    (E : ReducedCohomologyTheory.{u} C) (n : ℤ) :
    (ComposableArrows.mk₂
      ((E.E n).map (homMk (hX := BasedTopologicalSpace.isPointedCW_reducedMappingCone hf)
        (hY := BasedTopologicalSpace.isPointedCW_reducedSuspension (ofCWComplex X).property)
        (collapse f)).op)
      ((E.E n).map (homMk (hX := (ofCWComplex Y).property)
        (hY := BasedTopologicalSpace.isPointedCW_reducedMappingCone hf) (incl f)).op)).Exact := by
  let := cwComplex hf
  have : Fact ((BasedTopologicalSpace.reducedMappingCone f).basepoint ∈ skeletonLT
      (univ : Set (BasedTopologicalSpace.reducedMappingCone f).carrier) 1) :=
    ⟨basepoint_mem_skeletonLT_one hf⟩
  let B := subcomplex hf
  have hB : (B : Set (BasedTopologicalSpace.reducedMappingCone f).carrier) = range (incl f) :=
    coe_subcomplex hf
  have hb : (BasedTopologicalSpace.reducedMappingCone f).basepoint ∈ B :=
    hB.superset ⟨_, (incl f).map_basepoint_apply⟩
  -- `Y` is the subcomplex `B`, and the quotient by it is `ΣX`.
  let k : Y.carrier ≃ₜ (B : Set (BasedTopologicalSpace.reducedMappingCone f).carrier) :=
    (isClosedEmbedding_incl f).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hB.symm)
  obtain ⟨e, he, heπ⟩ := exists_homeomorph_pairQuotient hB
  let e' : pairQuotient (BasedTopologicalSpace.reducedMappingCone f) B ≅
      of _ (BasedTopologicalSpace.isPointedCW_reducedSuspension (ofCWComplex X).property) :=
    isoOfHomeo e he
  let k' : ofCWComplex Y ≅ ofSubcomplex (BasedTopologicalSpace.reducedMappingCone f) B hb :=
    isoOfHomeo k (Subtype.ext (incl f).map_basepoint_apply)
  have h₁ : pairQuotientπ (BasedTopologicalSpace.reducedMappingCone f) B hb ≫ e'.hom =
      homMk (collapse f) := by
    refine ((congrArg (_ ≫ ·) (isoOfHomeo_hom e he)).trans (homMk_comp _ _).symm).trans ?_
    refine congrArg homMk (BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun z ↦
      (BasedTopologicalSpace.Hom.comp_apply _ _ z).trans ?_)
    exact (congrArg e (BasedTopologicalSpace.pairQuotientπ_apply _ hb z)).trans (heπ z)
  have h₂ : k'.hom ≫ ofSubcomplexι (BasedTopologicalSpace.reducedMappingCone f) B hb =
      homMk (incl f) := by
    rw [isoOfHomeo_hom, ← homMk_comp]
    exact congrArg homMk (BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun y ↦
      (BasedTopologicalSpace.Hom.comp_apply _ _ y).trans
        (BasedTopologicalSpace.ofSubsetι_apply _ hb (k y)))
  have hE {P Q R : PointedCWHomotopyCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
      (E.E n).map g.op ≫ (E.E n).map f.op = (E.E n).map (f ≫ g).op :=
    ((E.E n).map_comp _ _).symm
  refine ComposableArrows.exact_mk₂_of_iso
    (E.exact_pairQuotient n (BasedTopologicalSpace.reducedMappingCone f) B hb)
    ((E.E n).mapIso e'.op) (Iso.refl _) ((E.E n).mapIso k'.symm.op) ?_ ?_
  · exact (Category.comp_id _).trans
      ((congrArg (fun g ↦ (E.E n).map (Quiver.Hom.op g)) h₁.symm).trans (hE _ _).symm)
  · refine (hE _ _).trans (.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun g ↦ (E.E n).map (Quiver.Hom.op g)) ((Iso.inv_comp_eq k').2 h₂.symm)

end MappingCone

/-! ### The exact sequence of a CW pair -/

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (X : BasedTopologicalSpace.{u})
  [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [hX : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)

/-! The two mapping cones from which the sequence is assembled: that of `i : A → X`, which is `X/A`,
and that of `X → C_i`, which is `ΣA`. -/

omit hX in
private lemma image_val_skeletonLT (n : ℕ) :
    letI := cwComplexUniv (A : Set X.carrier)
    Subtype.val '' (skeletonLT (univ : Set (A : Set X.carrier)) n : Set A) =
      (A : Set X.carrier) ∩ skeletonLT (univ : Set X.carrier) n :=
  (image_cwComplexUniv_skeletonLT (A : Set X.carrier) n).trans (coe_skeletonLT_subcomplex A n)

omit hX in
private lemma mapsTo_ofSubsetι_skeletonLT (n : ℕ) :
    letI := cwComplexUniv (A : Set X.carrier)
    MapsTo (DFunLike.coe (F := BasedTopologicalSpace.Hom (.ofSubset X A hA) X)
        (BasedTopologicalSpace.ofSubsetι X hA))
      (skeletonLT (univ : Set (A : Set X.carrier)) n : Set A)
      (skeletonLT (univ : Set X.carrier) n : Set X.carrier) := fun a ha ↦
  (BasedTopologicalSpace.ofSubsetι_apply X hA a).symm ▸
    ((image_val_skeletonLT X A n).subset ⟨a, ha, rfl⟩).2

include hX in
private lemma basepoint_ofSubset_mem_skeletonLT_one :
    letI := cwComplexUniv (A : Set X.carrier)
    (BasedTopologicalSpace.ofSubset X A hA).basepoint ∈
      skeletonLT (univ : Set (A : Set X.carrier)) 1 := by
  obtain ⟨a, ha, hab⟩ := (image_val_skeletonLT X A 1).superset ⟨hA, by exact_mod_cast hX.out⟩
  obtain rfl : a = ⟨X.basepoint, hA⟩ := Subtype.ext hab
  exact_mod_cast ha

variable {X A hA} in
/-- The mapping cone of `A → X` is isomorphic to `X/A`, compatibly with the maps from `X` and the
maps to `ΣA`. -/
private lemma exists_iso_pairQuotient {hC : BasedTopologicalSpace.isPointedCW
    (BasedTopologicalSpace.reducedMappingCone (BasedTopologicalSpace.ofSubsetι X hA))} :
    ∃ d : of _ hC ≅ pairQuotient X A, d.hom ≫ pairConnecting X A hA =
        homMk (collapse (BasedTopologicalSpace.ofSubsetι X hA)) ∧
      homMk (hX := (ofCWComplex X).property) (incl (BasedTopologicalSpace.ofSubsetι X hA)) ≫ d.hom =
        pairQuotientπ X A hA := by
  refine ⟨ObjectProperty.isoMk _
    (PointedHomotopyCat.coneIsoPairQuotient X hA A.hasHomotopyExtensionProperty_of_univ), ?_, ?_⟩
  all_goals
    have h := PointedHomotopyCat.coneIsoPairQuotient_hom X hA
      A.hasHomotopyExtensionProperty_of_univ
    refine ObjectProperty.hom_ext _ ?_
  · exact (congrArg (· ≫ (pairConnecting X A hA).hom) h).trans
      (quotient_map_toPairQuotient_comp_pairConnecting_hom X A hA)
  · exact (congrArg (PointedHomotopyCat.quotient.map (incl _) ≫ ·) h).trans
      ((PointedHomotopyCat.quotient.map_comp _ _).symm.trans
        (congrArg PointedHomotopyCat.quotient.map (toPairQuotient_comp_incl X hA)))

/-- The reversal of `ΣX`, an isomorphism which is its own inverse. -/
private lemma exists_reversal : ∃ ρ : reducedSuspension.obj (ofCWComplex X) ≅
    reducedSuspension.obj (ofCWComplex X),
      ρ.hom = homMk (BasedTopologicalSpace.reducedSuspensionReverse X) := by
  have h : homMk (hX := (reducedSuspension.obj (ofCWComplex X)).property)
      (hY := (reducedSuspension.obj (ofCWComplex X)).property)
      (BasedTopologicalSpace.reducedSuspensionReverse X) ≫
        homMk (BasedTopologicalSpace.reducedSuspensionReverse X) = 𝟙 _ :=
    ObjectProperty.hom_ext _ <| (PointedHomotopyCat.quotient.map_comp _ _).symm.trans <|
      (congrArg _
        BasedTopologicalSpace.reducedSuspensionReverse_comp_reducedSuspensionReverse).trans
        (PointedHomotopyCat.quotient.map_id _)
  exact ⟨⟨_, _, h, h⟩, rfl⟩

variable {X A hA} in
/-- The mapping cone of the inclusion of `X` in the mapping cone of `A → X` is isomorphic to `ΣA`,
compatibly with the maps from the mapping cone and, up to an automorphism of `ΣX`, the maps to
`ΣX`. -/
private lemma exists_iso_reducedSuspension
    {hC : BasedTopologicalSpace.isPointedCW (BasedTopologicalSpace.reducedMappingCone
      (BasedTopologicalSpace.ofSubsetι X hA))}
    {hC' : BasedTopologicalSpace.isPointedCW (BasedTopologicalSpace.reducedMappingCone
      (incl (BasedTopologicalSpace.ofSubsetι X hA)))} :
    ∃ (k : of _ hC' ≅ reducedSuspension.obj (ofSubcomplex X A hA))
      (ρ : reducedSuspension.obj (ofCWComplex X) ≅ reducedSuspension.obj (ofCWComplex X)),
      homMk (hX := hC) (incl (incl (BasedTopologicalSpace.ofSubsetι X hA))) ≫ k.hom =
        homMk (collapse (BasedTopologicalSpace.ofSubsetι X hA)) ∧
      k.hom ≫ reducedSuspension.map (ofSubcomplexι X A hA) =
        homMk (collapse (incl (BasedTopologicalSpace.ofSubsetι X hA))) ≫ ρ.hom := by
  obtain ⟨ρ, hρ⟩ := exists_reversal X
  let k : of _ hC' ≅ reducedSuspension.obj (ofSubcomplex X A hA) :=
    ObjectProperty.isoMk _ (PointedHomotopyCat.inclConeIso (BasedTopologicalSpace.ofSubsetι X hA))
  have h : k.inv ≫ homMk (collapse (incl (BasedTopologicalSpace.ofSubsetι X hA))) =
      reducedSuspension.map (ofSubcomplexι X A hA) ≫ ρ.hom := by
    rw [hρ]
    refine ObjectProperty.hom_ext _
      ((PointedHomotopyCat.inclConeIso_inv_comp_quotient_map_collapse _).trans ?_)
    rw [← BasedTopologicalSpace.reducedSuspension_map_comp_reducedSuspensionReverse]
    exact PointedHomotopyCat.quotient.map_comp _ _
  exact ⟨k, ρ.symm,
    ObjectProperty.hom_ext _ (PointedHomotopyCat.quotient_map_incl_comp_inclConeIso_hom _),
    ((Iso.comp_inv_eq ρ).2 (((Iso.inv_comp_eq k).1 h).trans (Category.assoc _ _ _).symm)).symm⟩

namespace ReducedCohomologyTheory

variable (E : ReducedCohomologyTheory.{u} C)

/-- The **connecting map** `δ : Eⁿ(A) ⟶ Eⁿ⁺¹(X/A)` of a CW pair in a reduced cohomology theory: the
suspension isomorphism `Eⁿ(A) ≅ Eⁿ⁺¹(ΣA)` followed by the pullback along the connecting morphism
`X/A ⟶ ΣA`. -/
def pairδ (n : ℤ) :
    (E.E n).obj (op (ofSubcomplex X A hA)) ⟶ (E.E (n + 1)).obj (op (pairQuotient X A)) :=
  (E.suspensionIso n).hom.app (op (ofSubcomplex X A hA)) ≫
    (E.E (n + 1)).map (pairConnecting X A hA).op

lemma pairδ_def (n : ℤ) : E.pairδ X A hA n =
    (E.suspensionIso n).hom.app (op (ofSubcomplex X A hA)) ≫
      (E.E (n + 1)).map (pairConnecting X A hA).op := (rfl)

/-- A morphism of reduced cohomology theories commutes with the connecting maps of CW pairs. -/
@[reassoc]
theorem Hom.pairδ_comm {E F : ReducedCohomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ) :
    E.pairδ X A hA n ≫ (φ.hom (n + 1)).app (op (pairQuotient X A)) =
      (φ.hom n).app (op (ofSubcomplex X A hA)) ≫ F.pairδ X A hA n := by
  rw [pairδ, pairδ, Category.assoc, (φ.hom (n + 1)).naturality]
  exact φ.comm_app_assoc n (op (ofSubcomplex X A hA)) _

private lemma map_op_comp_map_op (n : ℤ) {P Q R : PointedCWHomotopyCat.{u}} {f : P ⟶ Q}
    {g : Q ⟶ R} {k : P ⟶ R} (h : f ≫ g = k) :
    (E.E n).map g.op ≫ (E.E n).map f.op = (E.E n).map k.op := by
  rw [← Functor.map_comp, ← op_comp, h]

/-- The two exact sequences from which the sequence of a pair is assembled: those of the mapping
cones of `i : A → X` and of `X → C_i`. -/
private theorem exact_cones (n : ℤ) :
    (ComposableArrows.mk₂ (E.pairδ X A hA n) ((E.E (n + 1)).map (pairQuotientπ X A hA).op)).Exact ∧
      (ComposableArrows.mk₂ ((E.E n).map (ofSubcomplexι X A hA).op) (E.pairδ X A hA n)).Exact := by
  let := cwComplexUniv (A : Set X.carrier)
  have : T2Space (BasedTopologicalSpace.ofSubset X A hA).carrier :=
    inferInstanceAs (T2Space (A : Set X.carrier))
  have : Fact ((BasedTopologicalSpace.ofSubset X A hA).basepoint ∈
      skeletonLT (univ : Set (A : Set X.carrier)) 1) :=
    ⟨basepoint_ofSubset_mem_skeletonLT_one X A hA⟩
  have hsk := mapsTo_ofSubsetι_skeletonLT X A hA
  let := cwComplex hsk
  have : Fact ((BasedTopologicalSpace.reducedMappingCone
      (BasedTopologicalSpace.ofSubsetι X hA)).basepoint ∈ skeletonLT
        (univ : Set (BasedTopologicalSpace.reducedMappingCone
          (BasedTopologicalSpace.ofSubsetι X hA)).carrier) 1) :=
    ⟨basepoint_mem_skeletonLT_one hsk⟩
  have hsk' (n : ℕ) := mapsTo_incl_skeletonLT hsk n
  have hC := BasedTopologicalSpace.isPointedCW_reducedMappingCone hsk
  obtain ⟨d, hd, hd'⟩ := exists_iso_pairQuotient (hC := hC)
  obtain ⟨k, ρ, hk, hk'⟩ := exists_iso_reducedSuspension (hC := hC)
    (hC' := BasedTopologicalSpace.isPointedCW_reducedMappingCone hsk')
  have hδ : E.pairδ X A hA n ≫ (E.E (n + 1)).map d.hom.op =
      (E.suspensionIso n).hom.app (op (ofSubcomplex X A hA)) ≫
        (E.E (n + 1)).map (homMk (hX := hC) (collapse _)).op :=
    (Category.assoc _ _ _).trans (congrArg _ (E.map_op_comp_map_op _ hd))
  constructor
  · exact ComposableArrows.exact_mk₂_of_iso (E.exact_mappingCone hsk (n + 1))
      ((E.suspensionIso n).app (op (ofSubcomplex X A hA))) ((E.E (n + 1)).mapIso d.op)
      (Iso.refl _) hδ ((Category.comp_id _).trans (E.map_op_comp_map_op _ hd').symm)
  · refine ComposableArrows.exact_mk₂_of_iso (E.exact_mappingCone hsk' (n + 1))
      ((E.suspensionIso n).app (op (ofCWComplex X)) ≪≫ (E.E (n + 1)).mapIso ρ.op)
      ((E.suspensionIso n).app (op (ofSubcomplex X A hA)) ≪≫ (E.E (n + 1)).mapIso k.op)
      ((E.E (n + 1)).mapIso d.op) ?_ ?_
    · refine ((E.suspensionIso n).hom.naturality_assoc (ofSubcomplexι X A hA).op _).trans
        (.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg _ ((E.map_op_comp_map_op _ hk').trans (E.map_op_comp_map_op _ rfl).symm)
    · exact hδ.trans (.trans (congrArg _ (E.map_op_comp_map_op _ hk).symm)
        (Category.assoc _ _ _).symm)

/-- **The long exact sequence of a CW pair** in a reduced cohomology theory:
`Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X/A) → Eⁿ⁺¹(X)` is exact at its three middle terms, for every
integer `n`. -/
theorem exact_pairSequence (n : ℤ) :
    (ComposableArrows.mk₄ ((E.E n).map (pairQuotientπ X A hA).op)
      ((E.E n).map (ofSubcomplexι X A hA).op) (E.pairδ X A hA n)
      ((E.E (n + 1)).map (pairQuotientπ X A hA).op)).Exact :=
  have h := E.exact_cones X A hA n
  ComposableArrows.exact_of_δ₀ (E.exact_pairQuotient n X A hA)
    (ComposableArrows.exact_of_δ₀ h.2 h.1)

end ReducedCohomologyTheory

namespace ReducedHomologyTheory

variable (E : ReducedHomologyTheory.{u} C)

/-- The **connecting map** `∂ : Eₙ₊₁(X/A) ⟶ Eₙ(A)` of a CW pair in a reduced homology theory: the
map induced by the connecting morphism `X/A ⟶ ΣA`, followed by the inverse `Eₙ₊₁(ΣA) ≅ Eₙ(A)` of the
suspension isomorphism. -/
def pairδ (n : ℤ) : (E.E (n + 1)).obj (pairQuotient X A) ⟶ (E.E n).obj (ofSubcomplex X A hA) :=
  (E.E (n + 1)).map (pairConnecting X A hA) ≫
    (E.suspensionIso n).inv.app (ofSubcomplex X A hA)

lemma pairδ_def (n : ℤ) : E.pairδ X A hA n =
    (E.E (n + 1)).map (pairConnecting X A hA) ≫
      (E.suspensionIso n).inv.app (ofSubcomplex X A hA) := (rfl)

/-- The connecting map in homology is that of the opposite cohomology theory. -/
theorem op_pairδ (n : ℤ) : E.op.pairδ X A hA n = (E.pairδ X A hA n).op := by
  rw [ReducedCohomologyTheory.pairδ, pairδ, op_comp]
  exact congrArg (· ≫ _) (Category.comp_id _)

/-- A morphism of reduced homology theories commutes with the connecting maps of CW pairs. -/
@[reassoc]
theorem Hom.pairδ_comm {E F : ReducedHomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ) :
    E.pairδ X A hA n ≫ (φ.hom n).app (ofSubcomplex X A hA) =
      (φ.hom (n + 1)).app (pairQuotient X A) ≫ F.pairδ X A hA n := by
  rw [pairδ, pairδ, Category.assoc, ← Hom.comm_inv_app, (φ.hom (n + 1)).naturality_assoc]

/-- **The long exact sequence of a CW pair** in a reduced homology theory:
`Eₙ₊₁(X) → Eₙ₊₁(X/A) → Eₙ(A) → Eₙ(X) → Eₙ(X/A)` is exact at its three middle terms, for every
integer `n`. -/
theorem exact_pairSequence (n : ℤ) :
    (ComposableArrows.mk₄ ((E.E (n + 1)).map (pairQuotientπ X A hA)) (E.pairδ X A hA n)
      ((E.E n).map (ofSubcomplexι X A hA)) ((E.E n).map (pairQuotientπ X A hA))).Exact := by
  have h := E.op.exact_pairSequence X A hA n
  rw [E.op_pairδ X A hA n] at h
  exact ComposableArrows.exact_of_δ₀ (h.exact 2).unop.exact_toComposableArrows <|
    ComposableArrows.exact_of_δ₀ (h.exact 1).unop.exact_toComposableArrows
      (h.exact 0).unop.exact_toComposableArrows

end ReducedHomologyTheory

end TauCeti
