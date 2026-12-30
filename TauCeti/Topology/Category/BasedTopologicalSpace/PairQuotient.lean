/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Category.TopPair.Quotient
import TauCeti.Topology.Category.TopPair

/-!
# The cofiber sequence of a based pair

Let `X` be a based space and `A` a subset of `X` containing its basepoint. This file supplies the
two based maps of the cofiber sequence `A → X → X/A`:

* the subspace `A`, based at the basepoint of `X`
  (`TauCeti.BasedTopologicalSpace.ofSubset`), with its inclusion into `X`
  (`TauCeti.BasedTopologicalSpace.ofSubsetι`);
* the pointed quotient `X/A` (`TauCeti.BasedTopologicalSpace.pairQuotient`), the quotient
  `TopPair.ordinaryPairQuotient` of the pair `(X, A)` based at the collapsed point, with the
  collapse map `X → X/A` (`TauCeti.BasedTopologicalSpace.pairQuotientπ`). A map `X → Z` which sends
  `A` to the basepoint induces a based map `X/A → Z`
  (`TauCeti.BasedTopologicalSpace.pairQuotientDesc`), and a based map `X → Y` which sends `A` into
  `B` induces a based map `X/A → Y/B` (`TauCeti.BasedTopologicalSpace.pairQuotientMap`), which is a
  homeomorphism for a closed map that is bijective off `A` and `B`
  (`TauCeti.BasedTopologicalSpace.isHomeomorph_pairQuotientMap`).

The composite `A → X → X/A` is the basepoint-constant map
(`TauCeti.BasedTopologicalSpace.ofSubsetι_comp_pairQuotientπ`). Reduced cohomology theories are
required to carry this sequence to an exact sequence when `(X, A)` is a CW pair.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (quotient spaces)
  and Section 4.E, p. 448 (the exactness axiom of reduced cohomology theories).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier}

/-- A subspace `A` of a based space `X` containing its basepoint, based at that point. -/
@[expose, implicit_reducible]
def ofSubset (A : Set X.carrier) (hA : X.basepoint ∈ A) : BasedTopologicalSpace.{u} where
  carrier := A
  basepoint := ⟨X.basepoint, hA⟩

@[simp]
lemma ofSubset_basepoint (hA : X.basepoint ∈ A) :
    (ofSubset X A hA).basepoint = ⟨X.basepoint, hA⟩ :=
  (rfl)

/-- The inclusion `A ⟶ X` of a subspace containing the basepoint, a based map. -/
def ofSubsetι (hA : X.basepoint ∈ A) : ofSubset X A hA ⟶ X :=
  ⟨⟨Subtype.val, continuous_subtypeVal⟩, rfl⟩

@[simp]
lemma ofSubsetι_apply (hA : X.basepoint ∈ A) (a : A) :
    DFunLike.coe (F := Hom (ofSubset X A hA) X) (ofSubsetι X hA) a = a :=
  (rfl)

/-- The **pointed quotient** `X/A` of a based space by a subset, based at the collapsed point.
For `A` empty it is `X` with a disjoint basepoint added. -/
@[expose, implicit_reducible]
def pairQuotient (A : Set X.carrier) : BasedTopologicalSpace.{u} where
  carrier := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient
  basepoint := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint

@[simp]
lemma pairQuotient_basepoint :
    (pairQuotient X A).basepoint =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint :=
  (rfl)

/-- The collapse map `X ⟶ X/A`, a based map when `A` contains the basepoint. -/
def pairQuotientπ (hA : X.basepoint ∈ A) : X ⟶ pairQuotient X A :=
  ⟨(TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ.hom,
    (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map ⟨_, hA⟩⟩

@[simp]
lemma pairQuotientπ_apply (hA : X.basepoint ∈ A) (x : X.carrier) :
    DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA) x =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x :=
  (rfl)

/-- The composite `A ⟶ X ⟶ X/A` of the cofiber sequence is the basepoint-constant map. -/
@[reassoc]
lemma ofSubsetι_comp_pairQuotientπ (hA : X.basepoint ∈ A) :
    ofSubsetι X hA ≫ pairQuotientπ X hA =
      ⟨ContinuousMap.const _ (pairQuotient X A).basepoint, rfl⟩ :=
  Hom.ext <| ContinuousMap.ext fun a ↦ by
    rw [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map a

/-- The based map `X/A ⟶ Z` induced by a map `X → Z` which sends `A` to the basepoint. -/
def pairQuotientDesc {Z : BasedTopologicalSpace.{u}} (g : C(X.carrier, Z.carrier))
    (hg : ∀ a ∈ A, g a = Z.basepoint) : pairQuotient X A ⟶ Z where
  toContinuousMap := ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientDesc
    (TopCat.ofHom g) Z.basepoint fun a ↦ hg _ (by simp)).hom
  map_basepoint := TopPair.ordinaryPairQuotientDesc_basepoint _ _ _ _

@[simp]
theorem pairQuotientDesc_π {Z : BasedTopologicalSpace.{u}} (g : C(X.carrier, Z.carrier))
    (hg : ∀ a ∈ A, g a = Z.basepoint) (x : X.carrier) :
    DFunLike.coe (F := Hom (pairQuotient X A) Z) (pairQuotientDesc X g hg)
      ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x) = g x :=
  TopPair.ordinaryPairQuotientπ_desc_apply (TopPair.ofSubset (X := TopCat.of X.carrier) A) _ _ _ x

/-- A based map `X ⟶ Z` which sends `A` to the basepoint factors through `X/A`. -/
@[reassoc]
theorem pairQuotientπ_comp_pairQuotientDesc (hA : X.basepoint ∈ A) {Z : BasedTopologicalSpace.{u}}
    (g : X ⟶ Z) (hg : ∀ a ∈ A, g.toContinuousMap a = Z.basepoint) :
    pairQuotientπ X hA ≫ pairQuotientDesc X g.toContinuousMap hg = g :=
  Hom.ext <| ContinuousMap.ext fun x ↦ by
    rw [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact pairQuotientDesc_π X g.toContinuousMap hg x

/-- The collapse map `X ⟶ X/A` is surjective when `A` contains the basepoint. -/
theorem pairQuotientπ_surjective (hA : X.basepoint ∈ A) :
    Function.Surjective (DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA)) := by
  have : Nonempty (TopPair.ofSubset (X := TopCat.of X.carrier) A).snd := ⟨⟨_, hA⟩⟩
  intro z
  obtain ⟨x, hx⟩ :=
    (TopPair.ofSubset (X := TopCat.of X.carrier) A).isQuotientMap_ordinaryPairQuotientπ.surjective z
  exact ⟨x, (pairQuotientπ_apply X hA x).trans hx⟩

/-- Two based maps out of `X/A` agree if they agree on the image of `X`. -/
theorem pairQuotient_hom_ext {Z : BasedTopologicalSpace.{u}} {g h : pairQuotient X A ⟶ Z}
    (w : ∀ x, DFunLike.coe (F := Hom (pairQuotient X A) Z) g
        ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x) =
      DFunLike.coe (F := Hom (pairQuotient X A) Z) h
        ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x)) :
    g = h :=
  Hom.ext <| ContinuousMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ | rfl := TopPair.exists_ordinaryPairQuotientπ_or_eq_basepoint _ z
    · exact w x
    · exact g.map_basepoint.trans h.map_basepoint.symm

variable {X} {Y : BasedTopologicalSpace.{u}} {B : Set Y.carrier}

/-- The based map `X/A ⟶ Y/B` induced by a based map `g : X ⟶ Y` which sends `A` into `B`. -/
def pairQuotientMap (g : X ⟶ Y) (h : Set.MapsTo g.toContinuousMap A B) :
    pairQuotient X A ⟶ pairQuotient Y B :=
  ⟨(TopPair.ordinaryPairQuotientMap (TopPair.ofSubsetMap (X := TopCat.of X.carrier)
    (Y := TopCat.of Y.carrier) (TopCat.ofHom g.toContinuousMap) h)).hom,
    TopPair.ordinaryPairQuotientMap_basepoint _⟩

/-- The collapse maps are natural. -/
@[reassoc]
theorem pairQuotientπ_comp_pairQuotientMap (g : X ⟶ Y) (h : Set.MapsTo g.toContinuousMap A B)
    (hA : X.basepoint ∈ A) (hB : Y.basepoint ∈ B) :
    pairQuotientπ X hA ≫ pairQuotientMap g h = g ≫ pairQuotientπ Y hB :=
  Hom.ext <| ContinuousMap.ext fun x ↦ by
    rw [comp_eq_hom_comp, comp_eq_hom_comp, Hom.toContinuousMap_comp, Hom.toContinuousMap_comp,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    exact (TopPair.ordinaryPairQuotientπ_naturality_apply (TopPair.ofSubsetMap
      (X := TopCat.of X.carrier) (Y := TopCat.of Y.carrier) (TopCat.ofHom g.toContinuousMap) h)
        x).trans <| congrArg _ <| TopPair.ofSubsetMap_fst_apply (X := TopCat.of X.carrier)
          (Y := TopCat.of Y.carrier) (TopCat.ofHom g.toContinuousMap) h x

/-- A closed based map `g : X ⟶ Y` which sends `A` into a closed set `B` and restricts to a
bijection from `X \ A` to `Y \ B` induces a homeomorphism `X/A ⟶ Y/B`. -/
theorem isHomeomorph_pairQuotientMap {g : X ⟶ Y} (h : Set.MapsTo g.toContinuousMap A B)
    (hg : IsClosedMap g.toContinuousMap) (hB : IsClosed B)
    (hb : Set.BijOn g.toContinuousMap Aᶜ Bᶜ) :
    IsHomeomorph (pairQuotientMap g h).toContinuousMap := by
  have hfst : ⇑(TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of X.carrier)
      (Y := TopCat.of Y.carrier) (TopCat.ofHom g.toContinuousMap) h)) = g.toContinuousMap :=
    funext fun x ↦ TopPair.ofSubsetMap_fst_apply _ _ x
  refine TopPair.isHomeomorph_ordinaryPairQuotientMap _ ?_ ?_ ?_
  · rwa [hfst]
  · rwa [TopPair.range_ofSubset_map]
  · rwa [hfst, TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]

end TauCeti.BasedTopologicalSpace
