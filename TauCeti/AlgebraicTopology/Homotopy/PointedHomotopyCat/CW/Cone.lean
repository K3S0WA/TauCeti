/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Boundary
public import TauCeti.Topology.CWComplex.Classical.ReducedMappingCone
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Cone
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# The cone on a pointed CW complex as a CW pair

For a pointed CW complex `X`, the reduced cone `CX` and its base form a CW pair `(CX, X)`,
functorial in based maps (`TauCeti.CWPair.cone`). The map of pairs `(CX, X) ⟶ (ΣX, *)`,
`(t, x) ↦ [x, 1 - t]` (`TauCeti.CWPair.coneCollapse`), is natural and induces an isomorphism
`CX/X ≅ ΣX` (`TauCeti.CWPair.isIso_quotient_map_coneCollapse`). In the coordinate of `ΣX` the base
of the cone is at `1` and its apex is at `0`.

The boundary map of `(CX, X)`, followed by `Σ(X₊) ⟶ ΣX`, is the class of this isomorphism
(`TauCeti.CWPair.boundary_cone`). This fixes the sign with which the connecting map
`Eⁿ(X, *) ⟶ Eⁿ⁺¹(CX, X)` of an unreduced theory gives a suspension isomorphism
`Eⁿ(X, *) ≅ Eⁿ⁺¹(ΣX, *)`: with the coordinate `t` in place of `1 - t` the map would be the opposite
one.

Every CW pair `(X, A)` maps to the cone pair of `A₊` by a map which on `A` is the inclusion `A ⟶ A₊`
(`TauCeti.CWPair.exists_map_cone`): the homotopy extension property extends the contraction of `A`
in the cone to `X`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (cones and
  suspensions), and Section 4.3 (the cofiber sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

/-- The reduced suspension as an endofunctor of pointed CW complexes and based maps. -/
@[expose] def BasedTopologicalSpace.isPointedCW.reducedSuspension :
    BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory ⥤
      BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ BasedTopologicalSpace.reducedSuspension) fun X ↦
    BasedTopologicalSpace.isPointedCW_reducedSuspension X.property

namespace CWPair

open BasedTopologicalSpace BasedTopologicalSpace.reducedMappingCone

/-- The reduced cone on a pointed CW complex is a pointed CW complex, and with its base it is a CW
pair. -/
private lemma isPointedCW_and_exists_isCWPair {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    isPointedCW (reducedMappingCone (Hom.id X)) ∧
      ∃ h : IsEmbedding (TopCat.ofHom (incl (Hom.id X)).toContinuousMap),
        TopPair.isCWPair (TopPair.of (TopCat.ofHom (incl (Hom.id X)).toContinuousMap) h) := by
  obtain ⟨_, _, h⟩ := (isPointedCW_iff X).1 hX
  have : Fact _ := ⟨h⟩
  have hf (n : ℕ) : MapsTo (Hom.id X) (skeletonLT (univ : Set X.carrier) n)
      (skeletonLT (univ : Set X.carrier) n) := fun x hx ↦ (Hom.id_apply x).symm ▸ hx
  let := cwComplex hf
  have h₂ : T2Space (reducedMappingCone (Hom.id X)).carrier := inferInstance
  exact ⟨(isPointedCW_iff _).2 ⟨h₂, inferInstance, basepoint_mem_skeletonLT_one hf⟩,
    (isClosedEmbedding_incl _).isEmbedding, (TopPair.isCWPair_iff _).2 ⟨h₂,
      inferInstanceAs (CWComplex (univ : Set (reducedMappingCone (Hom.id X)).carrier)),
      subcomplex hf, coe_subcomplex hf⟩⟩

/-- The reduced cone on a pointed CW complex is a pointed CW complex. -/
lemma isPointedCW_cone {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    isPointedCW (reducedMappingCone (Hom.id X)) :=
  (isPointedCW_and_exists_isCWPair hX).1

/-- The base of the reduced cone on a pointed CW complex is embedded. -/
lemma isEmbedding_incl_cone {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    IsEmbedding (TopCat.ofHom (incl (Hom.id X)).toContinuousMap) :=
  (isPointedCW_and_exists_isCWPair hX).2.choose

/-- The reduced cone on a pointed CW complex and its base form a CW pair. -/
lemma isCWPair_cone {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    TopPair.isCWPair (TopPair.of (TopCat.ofHom (incl (Hom.id X)).toContinuousMap)
      (isEmbedding_incl_cone hX)) :=
  (isPointedCW_and_exists_isCWPair hX).2.choose_spec

/-- **The cone pair** `(CX, X)` of a pointed CW complex `X`: the reduced cone and its base. A based
map `g` acts by `(t, x) ↦ (t, g x)`. The body is exposed: the base of the cone, the pair
`CWPair.subspace.obj (CWPair.cone.obj X)`, is the pair `(X, ∅)` by definition, and the statements
below use this. -/
@[expose] def cone : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory ⥤ CWPair.{u} where
  obj X := ⟨TopPair.of (TopCat.ofHom (incl (Hom.id X.obj)).toContinuousMap)
    (isEmbedding_incl_cone X.property), isCWPair_cone X.property⟩
  map {X Y} g := ObjectProperty.homMk <| TopPair.ofHom
    (TopCat.ofHom (reducedMappingCone.map (idSquare g.hom)).toContinuousMap)
    (TopCat.ofHom g.hom.toContinuousMap) (by
      ext x
      exact (map_incl (idSquare g.hom) (show X.obj.carrier from x)).symm)
  map_id X := ObjectProperty.hom_ext _ <| TopPair.hom_ext_of_fst _ <|
    (congrArg (fun f : Hom _ _ ↦ TopCat.ofHom f.toContinuousMap)
      (functor.map_id (Arrow.mk (𝟙 X.obj)))).trans <| TopCat.ext fun x ↦ Hom.id_apply x
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _ <| TopPair.hom_ext_of_fst _ <|
    (congrArg (fun f : Hom _ _ ↦ TopCat.ofHom f.toContinuousMap)
      (functor.map_comp (idSquare f.hom) (idSquare g.hom))).trans <|
      TopCat.ext fun x ↦ Hom.comp_apply _ _ x

/-- The collapse `CX ⟶ ΣX`, `(t, x) ↦ [x, 1 - t]`, of the base of the reduced cone. -/
private abbrev coneCollapseMap (X : BasedTopologicalSpace.{u}) :
    reducedMappingCone (Hom.id X) ⟶ BasedTopologicalSpace.reducedSuspension.obj X :=
  collapse (Hom.id X) ≫ reducedSuspensionReverse X

private lemma coneCollapseMap_naturality {X Y : BasedTopologicalSpace.{u}} (g : X ⟶ Y) :
    functor.map (idSquare g) ≫ coneCollapseMap Y =
      coneCollapseMap X ≫ BasedTopologicalSpace.reducedSuspension.map g := by
  have h := collapseNatTrans.naturality (idSquare g)
  rw [collapseNatTrans_app, collapseNatTrans_app] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (reducedSuspension_map_comp_reducedSuspensionReverse g)

/-- **The collapse of the base of the cone**: the map of pairs `(CX, X) ⟶ (ΣX, *)` which sends the
cone point `(t, x)` to `[x, 1 - t]`, natural in based maps. In the coordinate of `ΣX` the base of
the cone is at `1` and its apex is at `0`. -/
def coneCollapse : cone.{u} ⟶ isPointedCW.reducedSuspension ⋙ pointed where
  app X := ObjectProperty.homMk <| TopPair.ofHom
    (TopCat.ofHom (coneCollapseMap X.obj).toContinuousMap)
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by
      ext x
      refine ((Hom.comp_apply _ _ _).trans ((congrArg _ (collapse_incl _ x)).trans ?_)).symm
      exact (reducedSuspensionReverse X.obj).map_basepoint)
  naturality X Y g := ObjectProperty.hom_ext _ <| TopPair.hom_ext_of_fst _ <| TopCat.ext fun z ↦
    (Hom.comp_apply _ _ z).symm.trans <| (DFunLike.congr_fun (congrArg Hom.toContinuousMap
      (coneCollapseMap_naturality g.hom)) z).trans (Hom.comp_apply _ _ z)

/-- The map `(CX, X) ⟶ (ΣX, *)` sends the cone point `(t, x)` to `[x, 1 - t]`. -/
lemma coneCollapse_app_line (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    (p : unitInterval × X.obj.carrier) :
    TopPair.Hom.fst (coneCollapse.app X).hom (line (Hom.id X.obj) p) =
      ReducedSuspension.mk (p.2, unitInterval.symm p.1) :=
  (Hom.comp_apply _ _ _).trans ((congrArg _ (collapse_line _ p)).trans
    (reducedSuspensionReverse_apply_mk _))

private lemma coneCollapseMap_eq_iff (X : BasedTopologicalSpace.{u})
    (z w : (reducedMappingCone (Hom.id X)).carrier) :
    (coneCollapseMap X).toContinuousMap z = (coneCollapseMap X).toContinuousMap w →
      z = w ∨ z ∈ range (incl (Hom.id X)) ∧ w ∈ range (incl (Hom.id X)) := by
  intro h
  have h' : collapse (Hom.id X) z = collapse (Hom.id X) w := by
    have := (Hom.comp_apply _ _ z).symm.trans (h.trans (Hom.comp_apply _ _ w))
    exact (reducedSuspensionReverse_reducedSuspensionReverse (X := X) _).symm.trans
      ((congrArg _ this).trans (reducedSuspensionReverse_reducedSuspensionReverse (X := X) _))
  by_cases hz : z ∈ range (incl (Hom.id X))
  · exact .inr ⟨hz, (collapse_eq_basepoint_iff _ w).1
      (h'.symm.trans ((collapse_eq_basepoint_iff _ z).2 hz))⟩
  · exact .inl (eq_of_collapse_eq _ hz h')

/-- The collapse induces an isomorphism `CX/X ≅ ΣX`. The target is written as the quotient of
`(ΣX, *)`. -/
theorem isIso_quotient_map_coneCollapse
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    IsIso (quotient.map (coneCollapse.app X)) := by
  refine isIso_quotient_map_of_isHomeomorph _ (isHomeomorph_iff_isQuotientMap_injective.2 ⟨?_, ?_⟩)
  · have h : IsQuotientMap (coneCollapseMap X.obj).toContinuousMap := by
      refine (congrArg IsQuotientMap (funext fun z ↦ Hom.comp_apply _ _ z)).mpr
        (IsQuotientMap.comp ?_ (isQuotientMap_collapse (Hom.id X.obj)))
      exact .of_inverse (reducedSuspensionReverse X.obj).toContinuousMap.continuous
        (reducedSuspensionReverse X.obj).toContinuousMap.continuous
        (reducedSuspensionReverse_reducedSuspensionReverse (X := X.obj))
    have : Nonempty ((isPointedCW.reducedSuspension ⋙ pointed).obj X).obj.snd := ⟨PUnit.unit⟩
    refine .of_comp (TopPair.ordinaryPairQuotientπ _).hom.continuous
      (TopPair.ordinaryPairQuotientMap _).hom.continuous ?_
    exact (congrArg IsQuotientMap (funext (TopPair.ordinaryPairQuotientπ_naturality_apply _))).mpr
      ((TopPair.isQuotientMap_ordinaryPairQuotientπ _).comp h)
  · intro z w h
    have : Nonempty (cone.obj X).obj.snd := ⟨X.obj.basepoint⟩
    obtain ⟨z, rfl⟩ := (cone.obj X).obj.isQuotientMap_ordinaryPairQuotientπ.surjective z
    obtain ⟨w, rfl⟩ := (cone.obj X).obj.isQuotientMap_ordinaryPairQuotientπ.surjective w
    rw [TopPair.ordinaryPairQuotientπ_naturality_apply,
      TopPair.ordinaryPairQuotientπ_naturality_apply, TopPair.ordinaryPairQuotientπ_eq_iff] at h
    refine ((cone.obj X).obj.ordinaryPairQuotientπ_eq_iff z w).2
      (coneCollapseMap_eq_iff X.obj z w ?_)
    obtain h | ⟨⟨_, h⟩, _, h'⟩ := h
    exacts [h, h.symm.trans h']

/-- The based map `X₊ ⟶ X` which is the identity on `X`. -/
abbrev forgetBasepoint (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    quotient.obj (subspace.obj (cone.obj X)) ⟶ X :=
  (quotientAdjunction.homEquiv (ambient.obj (pointed.obj X)) X).symm
    (ambientπ.app (pointed.obj X))

lemma forgetBasepoint_hom_apply_π (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    (x : X.obj.carrier) : (forgetBasepoint X).hom.toContinuousMap
      ((TopPair.ofTopCat (TopCat.of X.obj.carrier)).ordinaryPairQuotientπ x) = x :=
  (quotientAdjunction_homEquiv_symm_apply_π (ambient.obj (pointed.obj X)) X _ x).trans <|
    congrArg (fun k : TopPair.ofTopCat (TopCat.of X.obj.carrier) ⟶ (pointed.obj X).obj ↦
      TopPair.Hom.fst k x) (ambientπ_app_hom (pointed.obj X))

/-- The isomorphism `CX/X ⟶ ΣX` as a based map. -/
abbrev coneQuotientCollapse (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    quotient.obj (cone.obj X) ⟶ isPointedCW.reducedSuspension.obj X :=
  (quotientAdjunction.homEquiv _ _).symm (coneCollapse.app X)

/-- The collapse induces an isomorphism `CX/X ≅ ΣX`. -/
instance isIso_coneQuotientCollapse
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    IsIso (coneQuotientCollapse X) := by
  have := isIso_quotient_map_coneCollapse X
  rw [coneQuotientCollapse, Adjunction.homEquiv_counit]
  infer_instance

/-- The reduced cone `CX` as a pointed CW complex. -/
abbrev pointedCone (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory :=
  ⟨reducedMappingCone (Hom.id X.obj), isPointedCW_cone X.property⟩

/-- The map from the inclusion `X₊ ⟶ (CX)₊` to the inclusion `X ⟶ CX` given by the identities of `X`
and `CX`. -/
private lemma forgetBasepoint_comp_incl
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (forgetBasepoint X).hom ≫ (show X.obj ⟶ (pointedCone X).obj from incl (Hom.id X.obj)) =
      TopPair.pointedQuotientι (cone.obj X).obj ≫
        (forgetBasepoint (pointedCone X)).hom :=
  TopPair.pointedQuotient_hom_ext fun x ↦ by
    refine (Hom.comp_apply _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    refine (congrArg (incl (Hom.id X.obj)) (forgetBasepoint_hom_apply_π X x)).trans ?_
    refine .trans ?_ (congrArg _ (TopPair.pointedQuotientι_π (cone.obj X).obj x)).symm
    exact (forgetBasepoint_hom_apply_π (pointedCone X) _).symm

/-- The square of `CWPair.forgetBasepoint_comp_incl`. -/
private abbrev forgetBasepointSquare
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    Arrow.mk (TopPair.pointedQuotientι (cone.obj X).obj) ⟶
      Arrow.mk (show X.obj ⟶ (pointedCone X).obj from incl (Hom.id X.obj)) :=
  Arrow.homMk (forgetBasepoint X).hom (forgetBasepoint (pointedCone X)).hom
    (forgetBasepoint_comp_incl X)

/-- The two maps from the mapping cone of `X₊ ⟶ (CX)₊` to `ΣX` agree: through the mapping cone of
`X ⟶ CX` and the reversal, and through `CX/X`. -/
private lemma inclConeCollapse_comp_reverse
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    functor.map (forgetBasepointSquare X) ≫ (inclConeCollapse (Hom.id X.obj) ≫
        reducedSuspensionReverse X.obj) =
      TopPair.coneToPointedQuotient (cone.obj X).obj ≫ (coneQuotientCollapse X).hom := by
  refine reducedMappingCone.hom_ext _ (fun z ↦ ?_) fun q ↦ ?_
  · refine (Hom.comp_apply _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    refine (Hom.comp_apply _ _ _).trans
      ((congrArg _ (congrArg _ (map_incl (forgetBasepointSquare X) z))).trans ?_)
    refine .trans ?_ (congrArg _ (TopPair.coneToPointedQuotient_incl _ z)).symm
    refine (congrArg _ (inclConeCollapse_incl _ _)).trans ?_
    obtain ⟨x, rfl⟩ | rfl := TopPair.exists_ordinaryPairQuotientπ_or_eq_basepoint _ z
    · refine (congrArg _ (congrArg _ (forgetBasepoint_hom_apply_π (pointedCone X) x))).trans ?_
      refine .trans ?_ (congrArg _ (TopPair.pointedQuotientπ_π (cone.obj X).obj x)).symm
      exact ((quotientAdjunction_homEquiv_symm_apply_π (cone.obj X) _ (coneCollapse.app X) x).trans
        (Hom.comp_apply (reducedSuspensionReverse X.obj) (collapse (Hom.id X.obj)) x)).symm
    · refine (congrArg _ ((congrArg _ (forgetBasepoint (pointedCone X)).hom.map_basepoint).trans
        (Hom.map_basepoint_apply _))).trans ((Hom.map_basepoint_apply _).trans ?_)
      exact ((congrArg _ (TopPair.pointedQuotientπ (cone.obj X).obj).map_basepoint).trans
        (coneQuotientCollapse X).hom.map_basepoint).symm
  · refine (Hom.comp_apply _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    refine (Hom.comp_apply _ _ _).trans
      ((congrArg _ (congrArg _ (map_line (forgetBasepointSquare X) q))).trans ?_)
    refine .trans ?_ (congrArg _ (TopPair.coneToPointedQuotient_line _ q)).symm
    exact ((congrArg _ (inclConeCollapse_line _ _)).trans (Hom.map_basepoint_apply _)).trans
      (coneQuotientCollapse X).hom.map_basepoint.symm

/-- **The boundary map of the cone pair.** The boundary map of `(CX, X)` followed by `Σ(X₊) ⟶ ΣX` is
the class of the isomorphism `CX/X ⟶ ΣX`, `(t, x) ↦ [x, 1 - t]`. -/
theorem boundary_cone (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    boundary.app (cone.obj X) ≫ PointedCWHomotopyCat.reducedSuspension.map
        (PointedCWHomotopyCat.quotient.map (forgetBasepoint X)) =
      PointedCWHomotopyCat.quotient.map (coneQuotientCollapse X) := by
  have := (cone.obj X).isIso_quotient_map_coneToPointedQuotient
  refine ObjectProperty.hom_ext _ ((cancel_epi (PointedHomotopyCat.quotient.map
    (TopPair.coneToPointedQuotient (cone.obj X).obj))).1 ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (quotient_map_coneToPointedQuotient_comp_boundary_app_hom _)).trans ?_)
  refine .trans ?_ (PointedHomotopyCat.quotient.map_comp _ _)
  refine .trans ?_ (congrArg PointedHomotopyCat.quotient.map (inclConeCollapse_comp_reverse X))
  -- The sign of the Puppe sequence, for the identity of `X`.
  have h := PointedHomotopyCat.inclConeIso_inv_comp_quotient_map_collapse (Hom.id X.obj)
  rw [Iso.inv_comp_eq, PointedHomotopyCat.inclConeIso_hom, ← Functor.map_comp,
    show BasedTopologicalSpace.reducedSuspension.map (Hom.id X.obj) = 𝟙 _ from
      BasedTopologicalSpace.reducedSuspension.map_id _, Category.comp_id] at h
  have hc := collapseNatTrans.naturality (forgetBasepointSquare X)
  rw [collapseNatTrans_app, collapseNatTrans_app] at hc
  refine .trans ?_ ((congrArg (_ ≫ ·) h).trans (PointedHomotopyCat.quotient.map_comp _ _).symm)
  refine .trans ?_ (PointedHomotopyCat.quotient.map_comp _ _)
  refine .trans ?_ (congrArg PointedHomotopyCat.quotient.map hc.symm)
  exact (PointedHomotopyCat.quotient.map_comp _ _).symm

/-- A CW pair maps to the cone on `A₊`: there is a map of pairs `(X, A) ⟶ (C(A₊), A₊)` which on `A`
is the inclusion `A ⟶ A₊`. -/
theorem exists_map_cone (X : CWPair.{u}) :
    ∃ f : X ⟶ cone.obj (quotient.obj (subspace.obj X)),
      subspace.map f ≫ ambientπ.app (pointed.obj (quotient.obj (subspace.obj X))) =
        quotientAdjunction.unit.app (subspace.obj X) := by
  let W := quotient.obj (subspace.obj X)
  obtain ⟨_, _, A, hA⟩ := (TopPair.isCWPair_iff _).1 X.property
  have hE : HasHomotopyExtensionProperty (range X.obj.map) :=
    hA ▸ RelCWComplex.Subcomplex.hasHomotopyExtensionProperty_of_univ A
  let e := X.obj.isEmbedding_map.toHomeomorph
  have he (a : X.obj.snd) : e.symm ⟨X.obj.map a, mem_range_self a⟩ = a := e.symm_apply_apply a
  let i : X.obj.snd ⟶ TopCat.of W.obj.carrier := (subspace.obj X).obj.ordinaryPairQuotientπ
  -- Extend the contraction of `A` in the cone, run backwards from the apex.
  obtain ⟨F, -, hFA⟩ := hE.exists_extension
    (.const _ (BasedTopologicalSpace.reducedMappingCone (.id W.obj)).basepoint)
    ((BasedTopologicalSpace.reducedMappingCone.line (.id W.obj)).comp
      ⟨fun p ↦ (unitInterval.symm p.1, i (e.symm p.2)), by fun_prop⟩) (by
        rintro ⟨_, a, rfl⟩
        simp)
  refine ⟨ObjectProperty.homMk <| TopPair.ofHom (TopCat.ofHom (F.curry 1)) i ?_, ?_⟩
  · ext a
    refine .trans ?_ (hFA 1 ⟨X.obj.map a, mem_range_self a⟩).symm
    refine .trans ?_ (congrArg (fun b ↦ BasedTopologicalSpace.reducedMappingCone.line (.id W.obj)
      (unitInterval.symm 1, i b)) (he a)).symm
    rw [unitInterval.symm_one]
    exact ((BasedTopologicalSpace.reducedMappingCone.line_zero _ _).trans
      (congrArg _ (BasedTopologicalSpace.Hom.id_apply _))).symm
  · refine ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ ?_)
    rw [quotientAdjunction_unit_app_hom, TopPair.fst_pointedQuotientAdjunction_unit_app]
    refine (congrArg (i ≫ TopPair.Hom.fst ·) (ambientπ_app_hom (pointed.obj W))).trans ?_
    exact Category.comp_id _

end CWPair

end TauCeti
