/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PointedQuotient
public import TauCeti.Topology.Homotopy.ReducedMappingCone.PairQuotient
import TauCeti.Topology.Category.TopPair

/-!
# The mapping cone of a pair

Let `(X, A)` be a pair of spaces, where `A` may be empty and no basepoint is given. Write `X₊` for
the quotient `X/∅`, the space `X` with a disjoint basepoint. The inclusion and the collapse are
based maps `A₊ ⟶ X₊ ⟶ X/A` (`TopPair.pointedQuotientι`, `TopPair.pointedQuotientπ`), and collapsing
the cone is a based map from the reduced mapping cone of `A₊ ⟶ X₊` to `X/A`
(`TopPair.coneToPointedQuotient`), natural in the pair.

These maps are those of a based pair: `A₊` is isomorphic to its image `B` in `X₊`, which contains
the basepoint, and `X/A` is isomorphic to `X₊/B` (`TopPair.pointedQuotientRangeIso`,
`TopPair.pairQuotientRangeIso`). In this way statements about based pairs apply to all pairs.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (mapping cones and
  quotients).
-/

public section

noncomputable section

universe u

open CategoryTheory Set TauCeti Topology
open scoped unitInterval

namespace TopPair

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

variable (P : TopPair.{u})

/-- The based map `A₊ ⟶ X₊` induced by the inclusion of a pair `(X, A)`. -/
abbrev pointedQuotientι :
    pointedQuotient.obj (ofTopCat P.snd) ⟶ pointedQuotient.obj (ofTopCat P.fst) :=
  pointedQuotient.map (incl.map P.map)

/-- The based map `X₊ ⟶ X/A` of a pair `(X, A)`, induced by the map of pairs
`(X, ∅) ⟶ (X, A)`. -/
abbrev pointedQuotientπ : pointedQuotient.obj (ofTopCat P.fst) ⟶ pointedQuotient.obj P :=
  pointedQuotient.map P.j

/-! ### Values on points -/

lemma pointedQuotientι_π (a : P.snd) :
    (pointedQuotientι P).toContinuousMap ((ofTopCat P.snd).ordinaryPairQuotientπ a) =
      (ofTopCat P.fst).ordinaryPairQuotientπ (P.map a) :=
  ordinaryPairQuotientπ_naturality_apply (incl.map P.map) a

lemma pointedQuotientπ_π (x : P.fst) :
    (pointedQuotientπ P).toContinuousMap ((ofTopCat P.fst).ordinaryPairQuotientπ x) =
      P.ordinaryPairQuotientπ x :=
  ordinaryPairQuotientπ_naturality_apply P.j x

/-- The composite `A₊ ⟶ X₊ ⟶ X/A` is constant at the basepoint. -/
lemma pointedQuotientπ_pointedQuotientι (a : (pointedQuotient.obj (ofTopCat P.snd)).carrier) :
    (pointedQuotientπ P).toContinuousMap ((pointedQuotientι P).toContinuousMap a) =
      (pointedQuotient.obj P).basepoint := by
  obtain ⟨a, rfl⟩ | rfl := (ofTopCat P.snd).exists_ordinaryPairQuotientπ_or_eq_basepoint a
  · rw [pointedQuotientι_π, pointedQuotientπ_π]
    exact P.ordinaryPairQuotientπ_map a
  · exact (congrArg _ (pointedQuotientι P).map_basepoint).trans (pointedQuotientπ P).map_basepoint

private lemma injective_π (T : TopCat.{u}) :
    Function.Injective (ofTopCat T).ordinaryPairQuotientπ := fun x y h ↦
  (((ofTopCat T).ordinaryPairQuotientπ_eq_iff x y).1 h).resolve_right fun h ↦ h.1.choose.elim

private lemma π_ne_basepoint (T : TopCat.{u}) (x : T) :
    (ofTopCat T).ordinaryPairQuotientπ x ≠ (ofTopCat T).ordinaryPairQuotientBasepoint := fun h ↦
  (((ofTopCat T).ordinaryPairQuotientπ_eq_basepoint_iff x).1 h).choose.elim

/-- The image of `A₊` in `X₊` consists of the image of `A` and the basepoint. -/
lemma range_pointedQuotientι : range (pointedQuotientι P).toContinuousMap =
    insert (ofTopCat P.fst).ordinaryPairQuotientBasepoint
      ((ofTopCat P.fst).ordinaryPairQuotientπ '' range P.map) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ | rfl := (ofTopCat P.snd).exists_ordinaryPairQuotientπ_or_eq_basepoint a
    · exact .inr ⟨_, ⟨a, rfl⟩, (pointedQuotientι_π P a).symm⟩
    · exact .inl (pointedQuotientι P).map_basepoint
  · rintro (rfl | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact ⟨_, (pointedQuotientι P).map_basepoint⟩
    · exact ⟨_, pointedQuotientι_π P a⟩

/-- The basepoint of `X₊` lies in the image of `A₊`. -/
lemma basepoint_mem_range_pointedQuotientι : (pointedQuotient.obj (ofTopCat P.fst)).basepoint ∈
    range (pointedQuotientι P).toContinuousMap :=
  ⟨_, (pointedQuotientι P).map_basepoint⟩

private lemma π_mem_range_iff (x : P.fst) : (ofTopCat P.fst).ordinaryPairQuotientπ x ∈
    range (pointedQuotientι P).toContinuousMap ↔ x ∈ range P.map := by
  rw [range_pointedQuotientι, mem_insert_iff, (injective_π P.fst).mem_set_image]
  exact or_iff_right (π_ne_basepoint P.fst x)

private lemma pointedQuotientπ_eq_iff (z w : (pointedQuotient.obj (ofTopCat P.fst)).carrier) :
    (pointedQuotientπ P).toContinuousMap z = (pointedQuotientπ P).toContinuousMap w ↔
      z = w ∨ z ∈ range (pointedQuotientι P).toContinuousMap ∧
        w ∈ range (pointedQuotientι P).toContinuousMap := by
  have hb := basepoint_mem_range_pointedQuotientι P
  have hπ := (pointedQuotientπ P).map_basepoint
  obtain ⟨x, rfl⟩ | rfl := (ofTopCat P.fst).exists_ordinaryPairQuotientπ_or_eq_basepoint z <;>
    obtain ⟨y, rfl⟩ | rfl := (ofTopCat P.fst).exists_ordinaryPairQuotientπ_or_eq_basepoint w
  · rw [pointedQuotientπ_π, pointedQuotientπ_π, ordinaryPairQuotientπ_eq_iff, π_mem_range_iff,
      π_mem_range_iff, (injective_π P.fst).eq_iff]
  · rw [pointedQuotientπ_π, π_mem_range_iff, or_iff_right (π_ne_basepoint P.fst x)]
    exact (Eq.congr_right hπ).trans ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).trans
      (and_iff_left hb).symm)
  · rw [pointedQuotientπ_π, π_mem_range_iff, or_iff_right (π_ne_basepoint P.fst y).symm]
    exact (Eq.congr_left hπ).trans (eq_comm.trans
      ((P.ordinaryPairQuotientπ_eq_basepoint_iff y).trans (and_iff_right hb).symm))
  · simp

/-- The map `A₊ ⟶ X₊` is an embedding. -/
lemma isEmbedding_pointedQuotientι : IsEmbedding (pointedQuotientι P).toContinuousMap := by
  refine ⟨⟨le_antisymm (map_continuous _).le_induced fun U hU ↦ ?_⟩, fun z w h ↦ ?_⟩
  · -- An open set of `A₊` is the trace of an open set of `X₊`.
    obtain ⟨V, hV, hVU⟩ := P.isEmbedding_map.isInducing.isOpen_iff.1
      (hU.preimage (ofTopCat P.snd).ordinaryPairQuotientπ.hom.continuous)
    refine ⟨{z | (∃ x ∈ V, (ofTopCat P.fst).ordinaryPairQuotientπ x = z) ∨
        z = (ofTopCat P.fst).ordinaryPairQuotientBasepoint ∧
          (ofTopCat P.snd).ordinaryPairQuotientBasepoint ∈ U}, ?_, Set.ext fun z ↦ ?_⟩
    · refine (ofTopCat P.fst).isQuotientMap_ordinaryPairQuotient.isOpen_preimage.1
        (isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩)
      refine (congrArg IsOpen (Set.ext fun x ↦ ?_)).mpr hV
      refine (or_iff_left fun h ↦ π_ne_basepoint _ x h.1).trans ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rintro ⟨y, hy, hyx⟩
      exact injective_π _ hyx ▸ hy
    · obtain ⟨a, rfl⟩ | rfl := (ofTopCat P.snd).exists_ordinaryPairQuotientπ_or_eq_basepoint z
      · refine (Iff.trans ?_ (Set.ext_iff.1 hVU a))
        rw [mem_preimage, pointedQuotientι_π]
        refine (or_iff_left fun h ↦ π_ne_basepoint _ _ h.1).trans ⟨?_, fun hx ↦ ⟨_, hx, rfl⟩⟩
        rintro ⟨y, hy, hya⟩
        exact mem_preimage.2 (mem_of_eq_of_mem (injective_π _ hya).symm hy)
      · have h₀ : (pointedQuotientι P).toContinuousMap
            (ofTopCat P.snd).ordinaryPairQuotientBasepoint =
              (ofTopCat P.fst).ordinaryPairQuotientBasepoint := (pointedQuotientι P).map_basepoint
        refine ⟨?_, fun h ↦ .inr ⟨h₀, h⟩⟩
        rintro (⟨x, -, hx⟩ | h)
        exacts [(π_ne_basepoint _ x (hx.trans h₀)).elim, h.2]
  · obtain ⟨x, rfl⟩ | rfl := (ofTopCat P.snd).exists_ordinaryPairQuotientπ_or_eq_basepoint z <;>
      obtain ⟨y, rfl⟩ | rfl := (ofTopCat P.snd).exists_ordinaryPairQuotientπ_or_eq_basepoint w
    · rw [pointedQuotientι_π, pointedQuotientι_π] at h
      rw [P.isEmbedding_map.injective (injective_π _ h)]
    · rw [pointedQuotientι_π] at h
      exact (π_ne_basepoint _ _ (h.trans (pointedQuotientι P).map_basepoint)).elim
    · rw [pointedQuotientι_π] at h
      exact (π_ne_basepoint _ _ (h.symm.trans (pointedQuotientι P).map_basepoint)).elim
    · rfl

private lemma isQuotientMap_pointedQuotientπ :
    IsQuotientMap (pointedQuotientπ P).toContinuousMap := by
  refine .of_comp (f := Sum.elim (ofTopCat P.fst).ordinaryPairQuotientπ
    (fun _ : PUnit.{u + 1} ↦ (ofTopCat P.fst).ordinaryPairQuotientBasepoint))
    (ofTopCat P.fst).isQuotientMap_ordinaryPairQuotient.continuous (map_continuous _) ?_
  refine (congrArg IsQuotientMap (funext ?_)).mpr P.isQuotientMap_ordinaryPairQuotient
  rintro (x | _)
  · exact pointedQuotientπ_π P x
  · exact (pointedQuotientπ P).map_basepoint

/-! ### The based pair `(X₊, A₊)` -/

/-- The space `A₊` is isomorphic to its image in `X₊`. -/
def pointedQuotientRangeIso : pointedQuotient.obj (ofTopCat P.snd) ≅
    BasedTopologicalSpace.ofSubset (pointedQuotient.obj (ofTopCat P.fst))
      (range (pointedQuotientι P).toContinuousMap) (basepoint_mem_range_pointedQuotientι P) :=
  BasedTopologicalSpace.isoOfHomeo (isEmbedding_pointedQuotientι P).toHomeomorph
    (Subtype.ext (pointedQuotientι P).map_basepoint)

/-- The inclusion of the image of `A₊` in `X₊` corresponds to the map `A₊ ⟶ X₊`. -/
@[reassoc]
lemma pointedQuotientRangeIso_hom_comp_ofSubsetι :
    (pointedQuotientRangeIso P).hom ≫
        ofSubsetι _ (basepoint_mem_range_pointedQuotientι P) = pointedQuotientι P :=
  Hom.ext <| ContinuousMap.ext fun x ↦ by
    refine (Hom.comp_apply _ _ x).trans ((ofSubsetι_apply _ _ _).trans ?_)
    rw [pointedQuotientRangeIso, BasedTopologicalSpace.isoOfHomeo_hom]
    rfl

private lemma pointedQuotientπ_of_mem_range (z : (pointedQuotient.obj (ofTopCat P.fst)).carrier)
    (hz : z ∈ range (pointedQuotientι P).toContinuousMap) :
    (pointedQuotientπ P).toContinuousMap z = (pointedQuotient.obj P).basepoint := by
  obtain ⟨a, rfl⟩ := hz
  exact pointedQuotientπ_pointedQuotientι P a

private lemma isHomeomorph_pairQuotientDesc : IsHomeomorph (pairQuotientDesc
    (Z := pointedQuotient.obj P) _ (pointedQuotientπ P).toContinuousMap
      (pointedQuotientπ_of_mem_range P)).toContinuousMap := by
  have hb := basepoint_mem_range_pointedQuotientι P
  have hπ (z) : (pairQuotientDesc (Z := pointedQuotient.obj P) _
      (pointedQuotientπ P).toContinuousMap (pointedQuotientπ_of_mem_range P)).toContinuousMap
      ((ofSubset (X := TopCat.of
        (pointedQuotient.obj (ofTopCat P.fst)).carrier)
          (range (pointedQuotientι P).toContinuousMap)).ordinaryPairQuotientπ z) =
      (pointedQuotientπ P).toContinuousMap z := pairQuotientDesc_π _ _ _ z
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨.of_comp (ordinaryPairQuotientπ _).hom.continuous (map_continuous _)
      ((congrArg IsQuotientMap (funext hπ)).mpr (isQuotientMap_pointedQuotientπ P)),
      fun z w h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := pairQuotientπ_surjective _ hb z
  obtain ⟨y, rfl⟩ := pairQuotientπ_surjective _ hb w
  rw [pairQuotientπ_apply, pairQuotientπ_apply] at h ⊢
  refine ((ofSubset (X := TopCat.of (pointedQuotient.obj (ofTopCat P.fst)).carrier)
    (range (pointedQuotientι P).toContinuousMap)).ordinaryPairQuotientπ_eq_iff x y).2 ?_
  rw [range_ofSubset_map]
  exact (pointedQuotientπ_eq_iff P x y).1 ((hπ x).symm.trans (h.trans (hπ y)))

/-- The quotient `X/A` is isomorphic to the quotient of `X₊` by the image of `A₊`. -/
def pairQuotientRangeIso : BasedTopologicalSpace.pairQuotient (pointedQuotient.obj (ofTopCat P.fst))
    (range (pointedQuotientι P).toContinuousMap) ≅ pointedQuotient.obj P :=
  BasedTopologicalSpace.isoOfHomeo (isHomeomorph_pairQuotientDesc P).homeomorph
    (pairQuotientDesc (Z := pointedQuotient.obj P) _ (pointedQuotientπ P).toContinuousMap
      (pointedQuotientπ_of_mem_range P)).map_basepoint

/-- The collapse of `X₊` onto its quotient by the image of `A₊` corresponds to the map
`X₊ ⟶ X/A`. -/
@[reassoc]
lemma pairQuotientπ_comp_pairQuotientRangeIso_hom :
    pairQuotientπ _ (basepoint_mem_range_pointedQuotientι P) ≫ (pairQuotientRangeIso P).hom =
      pointedQuotientπ P := by
  have h : (pairQuotientRangeIso P).hom = pairQuotientDesc (Z := pointedQuotient.obj P) _
      (pointedQuotientπ P).toContinuousMap (pointedQuotientπ_of_mem_range P) :=
    BasedTopologicalSpace.isoOfHomeo_hom _ _
  exact (congrArg (_ ≫ ·) h).trans
    (pairQuotientπ_comp_pairQuotientDesc _ _ (pointedQuotientπ P) (pointedQuotientπ_of_mem_range P))

/-! ### The mapping cone of `A₊ ⟶ X₊` -/

/-- The based map from the reduced mapping cone of `A₊ ⟶ X₊` to `X/A` which collapses the cone. -/
def coneToPointedQuotient : reducedMappingCone (pointedQuotientι P) ⟶ pointedQuotient.obj P :=
  desc _ (pointedQuotientπ P) <| (ContinuousMap.HomotopyRel.refl (.const _ _) _).cast
    (ContinuousMap.ext (pointedQuotientπ_pointedQuotientι P)).symm rfl

lemma coneToPointedQuotient_incl (x : (pointedQuotient.obj (ofTopCat P.fst)).carrier) :
    (coneToPointedQuotient P).toContinuousMap (reducedMappingCone.incl (pointedQuotientι P) x) =
      (pointedQuotientπ P).toContinuousMap x :=
  desc_incl _ _ _ x

/-- The cone is sent to the basepoint. -/
lemma coneToPointedQuotient_line (p : I × (pointedQuotient.obj (ofTopCat P.snd)).carrier) :
    (coneToPointedQuotient P).toContinuousMap (line (pointedQuotientι P) p) =
      (pointedQuotient.obj P).basepoint :=
  desc_line _ _ _ p

/-- The square formed by the maps `A₊ ⟶ X₊` and `B₊ ⟶ Y₊` for a map of pairs
`(X, A) ⟶ (Y, B)`. -/
abbrev pointedQuotientιMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    Arrow.mk (pointedQuotientι P) ⟶ Arrow.mk (pointedQuotientι Q) :=
  Arrow.homMk (pointedQuotient.map (incl.map (Hom.snd f)))
    (pointedQuotient.map (incl.map (Hom.fst f))) <| by
      refine (pointedQuotient.map_comp _ _).symm.trans (.trans ?_ (pointedQuotient.map_comp _ _))
      rw [← incl.map_comp, ← incl.map_comp, Hom.w]

/-- Collapsing the cone is natural in the pair. -/
@[reassoc]
lemma map_comp_coneToPointedQuotient {P Q : TopPair.{u}} (f : P ⟶ Q) :
    (reducedMappingCone.map (pointedQuotientιMap f) :
        reducedMappingCone (pointedQuotientι P) ⟶ reducedMappingCone (pointedQuotientι Q)) ≫
      coneToPointedQuotient Q = coneToPointedQuotient P ≫ pointedQuotient.map f := by
  refine reducedMappingCone.hom_ext _ (fun x ↦ ?_) fun p ↦ ?_
  · refine (Hom.comp_apply _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    refine (congrArg _ (reducedMappingCone.map_incl _ x)).trans ?_
    refine (coneToPointedQuotient_incl Q _).trans (.trans ?_
      (congrArg _ (coneToPointedQuotient_incl P x)).symm)
    have h : pointedQuotient.map (incl.map (Hom.fst f)) ≫ pointedQuotientπ Q =
        pointedQuotientπ P ≫ pointedQuotient.map f := by
      refine (pointedQuotient.map_comp _ _).symm.trans (.trans ?_ (pointedQuotient.map_comp _ _))
      exact congrArg _ (hom_ext_of_fst _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    exact (Hom.comp_apply _ _ x).symm.trans
      ((DFunLike.congr_fun (congrArg Hom.toContinuousMap h) x).trans (Hom.comp_apply _ _ x))
  · refine (Hom.comp_apply _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    refine (congrArg _ (reducedMappingCone.map_line _ p)).trans ?_
    refine (coneToPointedQuotient_line Q _).trans (.trans ?_
      (congrArg _ (coneToPointedQuotient_line P p)).symm)
    exact (pointedQuotient.map f).map_basepoint.symm

/-- For the pair of `X₊` and the image of `A₊`, collapsing the cone is
`BasedTopologicalSpace.reducedMappingCone.toPairQuotient`. -/
lemma map_comp_toPairQuotient :
    (reducedMappingCone.map (Arrow.homMk (pointedQuotientRangeIso P).hom (𝟙 _)
      ((pointedQuotientRangeIso_hom_comp_ofSubsetι P).trans (Category.comp_id _).symm) :
        Arrow.mk (pointedQuotientι P) ⟶
          Arrow.mk (ofSubsetι _ (basepoint_mem_range_pointedQuotientι P))) :
        reducedMappingCone (pointedQuotientι P) ⟶ reducedMappingCone (ofSubsetι _ _)) ≫
      toPairQuotient _ (basepoint_mem_range_pointedQuotientι P) ≫ (pairQuotientRangeIso P).hom =
        coneToPointedQuotient P := by
  have hb := basepoint_mem_range_pointedQuotientι P
  refine reducedMappingCone.hom_ext _ (fun x ↦ ?_) fun p ↦ ?_
  · refine (Hom.comp_apply _ _ _).trans ((Hom.comp_apply _ _ _).trans ?_)
    refine (congrArg _ (congrArg _ (reducedMappingCone.map_incl _ x))).trans ?_
    refine (congrArg _ (toPairQuotient_incl _ hb _)).trans (.trans ?_
      (coneToPointedQuotient_incl P x).symm)
    refine (congrArg _ (pairQuotientπ_apply _ hb _).symm).trans ?_
    refine (congrArg _ (congrArg _ (Hom.id_apply (X := pointedQuotient.obj _) x))).trans ?_
    exact ((Hom.comp_apply _ _ x).symm.trans
      (DFunLike.congr_fun (congrArg Hom.toContinuousMap
        (pairQuotientπ_comp_pairQuotientRangeIso_hom P)) x))
  · refine (Hom.comp_apply _ _ _).trans ((Hom.comp_apply _ _ _).trans ?_)
    refine (congrArg _ (congrArg _ (reducedMappingCone.map_line _ p))).trans ?_
    refine (congrArg _ (toPairQuotient_line _ hb _)).trans (.trans ?_
      (coneToPointedQuotient_line P p).symm)
    exact (pairQuotientRangeIso P).hom.map_basepoint

end TopPair
