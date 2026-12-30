/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WeakEquivalence
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.CWComplex.Classical.MappingCylinder
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Maps of pointed CW complexes as inclusions of subcomplexes

Up to pointed homotopy equivalence of the target, every pointed homotopy class of maps of pointed CW
complexes is the inclusion of a subcomplex: replace a representative by a cellular one, and the
target by the mapping cylinder.

The mapping cylinder is the unreduced one, based at the end which is the source. So the source is
embedded as a subcomplex with the same cells, and the cylinder on its basepoint is a `1`-cell.

* `TauCeti.PointedCWHomotopyCat.isoOfSubcomplex` identifies a pointed CW complex embedded as a
  subcomplex with this subcomplex.
* `TauCeti.PointedCWHomotopyCat.exists_isClosedEmbedding_of_hom` keeps the given cells of the
  source. It is the form needed to glue two mapping cylinders along their common source.
* `TauCeti.PointedCWHomotopyCat.exists_subcomplex_of_hom` is the statement in the pointed homotopy
  category: every morphism is isomorphic to the inclusion of a subcomplex.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter 0
  and Section 4.1
  (mapping cylinders of cellular maps).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.PointedCWHomotopyCat

open BasedTopologicalSpace

section Embedding

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)
  {Z : BasedTopologicalSpace.{u}} (hZ : isPointedCW Z) (i : Z ⟶ X)
  (hi : IsEmbedding i.toContinuousMap) (hr : range i.toContinuousMap = A)

/-- A based embedding `i` of a pointed CW complex `Z` onto a subcomplex identifies `Z` with it. -/
def isoOfSubcomplex : of Z hZ ≅ ofSubcomplex X A hA :=
  isoOfHomeo (hi.toHomeomorph.trans (.setCongr hr)) (Subtype.ext i.map_basepoint)

@[simp]
lemma isoOfSubcomplex_hom : (isoOfSubcomplex X A hA hZ i hi hr).hom =
    homMk (X := Z) (Y := ofSubset X A hA)
      ⟨⟨fun z ↦ ⟨i.toContinuousMap z, hr.subset (mem_range_self z)⟩, by fun_prop⟩,
        Subtype.ext i.map_basepoint⟩ :=
  isoOfHomeo_hom _ _

@[reassoc]
lemma isoOfSubcomplex_hom_comp_ofSubcomplexι :
    (isoOfSubcomplex X A hA hZ i hi hr).hom ≫ ofSubcomplexι X A hA = homMk i := by
  rw [isoOfSubcomplex_hom, ← homMk_comp]
  exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun z ↦
    (Hom.comp_apply _ _ z).trans (ofSubsetι_apply X hA _)))

end Embedding

/-- **The mapping cylinder of a map of pointed CW complexes.** For a pointed homotopy class
`f : S ⟶ T` there are a pointed CW complex `M`, a based closed embedding `i : S ⟶ M` onto a
subcomplex which preserves and reflects skeleta, and an isomorphism `M ≅ T` under which `i` becomes
`f`. -/
theorem exists_isClosedEmbedding_of_hom (S : BasedTopologicalSpace.{u}) [T2Space S.carrier]
    [CWComplex (univ : Set S.carrier)] [Fact (S.basepoint ∈ skeletonLT (univ : Set S.carrier) 1)]
    {T : PointedCWHomotopyCat.{u}} (f : ofCWComplex S ⟶ T) :
    ∃ (M : BasedTopologicalSpace.{u}) (_ : T2Space M.carrier)
      (_ : CWComplex (univ : Set M.carrier))
      (_ : Fact (M.basepoint ∈ skeletonLT (univ : Set M.carrier) 1))
      (A : CWComplex.Subcomplex (univ : Set M.carrier)) (i : S ⟶ M) (e : ofCWComplex M ≅ T),
        IsClosedEmbedding i.toContinuousMap ∧ range i.toContinuousMap = A ∧
        (∀ (n : ℕ) (x : S.carrier), i.toContinuousMap x ∈ skeletonLT (univ : Set M.carrier) n ↔
          x ∈ skeletonLT (univ : Set S.carrier) n) ∧
        PointedHomotopyCat.quotient.map i ≫ e.hom.hom = f.hom := by
  obtain ⟨_, _, hT⟩ := (isPointedCW_iff _).1 T.property
  obtain ⟨φ, hφ⟩ := homMk_surjective (hY := T.property) f
  -- Replace the representative by a cellular one.
  have hS : S.basepoint ∈ skeletonLT (univ : Set S.carrier) 1 := Fact.out
  obtain ⟨g, hg, hφg⟩ := exists_homotopicRel_mapsTo_skeletonLT_univ φ.toContinuousMap
    (singletonSubcomplex hS) (by simpa using φ.map_basepoint ▸ hT)
  rw [coe_singletonSubcomplex] at hφg
  have hg₀ : g S.basepoint = T.obj.as.basepoint :=
    (hφg.fst_eq_snd rfl).symm.trans φ.map_basepoint
  let cw := MappingCylinder.cwComplex hg
  let M : BasedTopologicalSpace.{u} := ⟨MappingCylinder g, MappingCylinder.incl g S.basepoint⟩
  have hM : M.basepoint ∈ skeletonLT (univ : Set M.carrier) 1 :=
    (MappingCylinder.incl_mem_skeletonLT_iff hg).2 Fact.out
  have : Fact (M.basepoint ∈ skeletonLT (univ : Set M.carrier) 1) := ⟨hM⟩
  let i : S ⟶ M := ⟨MappingCylinder.incl g, rfl⟩
  let p : M ⟶ T.obj.as := ⟨MappingCylinder.proj g, by simpa [M] using hg₀⟩
  -- The projection is a homotopy equivalence, hence an isomorphism by Whitehead's theorem.
  have hw : (MappingCylinder.proj g).IsWeakHomotopyEquivalence := by
    rw [← MappingCylinder.homotopyEquiv_toFun]
    exact (MappingCylinder.homotopyEquiv g).isWeakHomotopyEquivalence
  have hp : IsIso (homMk p : ofCWComplex M ⟶ of T.obj.as T.property) :=
    (isIso_iff_weakEquivalences _).2 (PointedHomotopyCat.weakEquivalences_quotient_map_iff.2 hw)
  obtain ⟨A, hA⟩ := MappingCylinder.exists_subcomplex_coe_eq_range_incl hg
  refine ⟨M, inferInstanceAs (T2Space (MappingCylinder g)), cw, this, A, i, @asIso _ _ _ _ _ hp,
    MappingCylinder.isClosedEmbedding_incl, hA.symm,
    fun n x ↦ MappingCylinder.incl_mem_skeletonLT_iff hg, ?_⟩
  rw [← hφ]
  refine (PointedHomotopyCat.quotient.map_comp i p).symm.trans <|
    (PointedHomotopyCat.quotient_map_eq_iff _ _).2 ?_
  rw [comp_eq_hom_comp, Hom.toContinuousMap_comp]
  -- The maps underlying the based maps `p` and `i` are the projection and the inclusion.
  change ((MappingCylinder.proj g).comp (MappingCylinder.incl g)).HomotopicRel _ _
  rw [MappingCylinder.proj_comp_incl]
  exact hφg.symm

/-- **Every morphism is the inclusion of a subcomplex**, up to isomorphism in the pointed homotopy
category of pointed CW complexes. -/
theorem exists_subcomplex_of_hom {S T : PointedCWHomotopyCat.{u}} (f : S ⟶ T) :
    ∃ (X : BasedTopologicalSpace.{u}) (_ : T2Space X.carrier)
      (_ : CWComplex (univ : Set X.carrier))
      (_ : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1))
      (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)
      (e : ofSubcomplex X A hA ≅ S) (e₁ : ofCWComplex X ≅ T),
        ofSubcomplexι X A hA ≫ e₁.hom = e.hom ≫ f := by
  obtain ⟨_, _, hS⟩ := (isPointedCW_iff _).1 S.property
  have : Fact (S.obj.as.basepoint ∈ skeletonLT (univ : Set S.obj.as.carrier) 1) := ⟨hS⟩
  obtain ⟨M, _, _, hM, A, i, e₁, hi, hA, -, hf⟩ := exists_isClosedEmbedding_of_hom S.obj.as f
  have hA₀ : M.basepoint ∈ A := hA.subset ⟨_, i.map_basepoint⟩
  let e := isoOfSubcomplex M A hA₀ S.property i hi.isEmbedding hA
  refine ⟨M, _, _, hM, A, hA₀, e.symm, e₁, (Iso.eq_inv_comp e).2 ?_⟩
  exact (isoOfSubcomplex_hom_comp_ofSubcomplexι_assoc M A hA₀ S.property i hi.isEmbedding hA
    e₁.hom).trans (ObjectProperty.hom_ext _ hf)

end TauCeti.PointedCWHomotopyCat
