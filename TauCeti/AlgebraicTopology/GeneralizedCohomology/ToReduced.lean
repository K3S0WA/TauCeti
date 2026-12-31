/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.Quotient
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.Triple
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.ToUnreduced
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Cone
import TauCeti.Algebra.Homology.ExactSequence

/-!
# The reduced cohomology theory of an unreduced cohomology theory

For an unreduced cohomology theory `E` on CW pairs with values in an abelian category,
`Rⁿ(X) = Eⁿ(X, *)` is a reduced cohomology theory on pointed CW complexes
(`TauCeti.UnreducedCohomologyTheory.toReduced`), functorially in `E`
(`TauCeti.UnreducedCohomologyTheory.toReducedFunctor`).

The suspension isomorphism is `Eⁿ(X, *) ⟶ Eⁿ⁺¹(CX, X) ≅ Eⁿ⁺¹(ΣX, *)`. The first map is the
connecting map of the triple `(CX, X, *)` (`TauCeti.UnreducedCohomologyTheory.coneδ`), an
isomorphism because the cone is contractible. The second is the inverse of the pullback along the
collapse `(CX, X) ⟶ (ΣX, *)`, `(t, x) ↦ [x, 1 - t]`, an isomorphism because the relative groups of
a CW pair are those of its quotient. The base of the cone is at `1` in the coordinate of `ΣX`; with
the base at `0` the suspension isomorphism would change its sign.

Exactness for a subcomplex `A` of `X` containing the basepoint is the sequence of the triple
`(X, A, *)`. The wedge axiom is additivity for the pairs `(Xᵢ, *)`, since the quotient of their
disjoint union is the wedge sum.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.3 and Section 3.1
  (reduced and unreduced theories).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

/-! ### The triple of a based inclusion -/

namespace UnreducedCohomologyTheory

open CWPair CWTriple

section BasedTriple

variable {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (i : X ⟶ Y)
  (hi : IsEmbedding (TopCat.ofHom i.hom.toContinuousMap))
  (hP : TopPair.isCWPair (TopPair.of (TopCat.ofHom i.hom.toContinuousMap) hi))

/-- The map of pairs `(Y, *) ⟶ (Y, X)` of a based inclusion `X ⟶ Y`. -/
private abbrev pointedToPair :
    pointed.obj Y ⟶ (⟨TopPair.of (TopCat.ofHom i.hom.toContinuousMap) hi, hP⟩ : CWPair.{u}) :=
  ObjectProperty.homMk <| TopPair.ofHom (𝟙 _) (TopCat.ofHom (.const _ X.obj.basepoint)) (by
    ext; exact i.hom.map_basepoint)

/-- The triple `(Y, X, *)` of a based inclusion `X ⟶ Y`. -/
private abbrev basedTopTriple : TopTriple.{u} :=
  .of (BasedTopologicalSpace.toTopPair.obj X.obj).map (TopCat.ofHom i.hom.toContinuousMap)
    (BasedTopologicalSpace.toTopPair.obj X.obj).prop hi

/-- The pair `(Y, *)` of the triple of a based inclusion `X ⟶ Y`. -/
private def basedTotalIso : TopTriple.totalPair.obj (basedTopTriple i hi) ≅
    BasedTopologicalSpace.toTopPair.obj Y.obj where
  hom := TopPair.ofHom (𝟙 _) (𝟙 _) (by ext; exact i.hom.map_basepoint.symm)
  inv := TopPair.ofHom (𝟙 _) (𝟙 _) (by ext; exact i.hom.map_basepoint)

variable {C : Type*} [Category* C] [Abelian C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- The exact sequence `Eⁿ(Y, X) → Eⁿ(Y, *) → Eⁿ(X, *) → Eⁿ⁺¹(Y, X) → Eⁿ⁺¹(Y, *)` of a based
inclusion `X ⟶ Y` of pointed CW complexes whose image is a subcomplex. -/
private theorem exact_basedTriple :
    let P : CWPair.{u} := ⟨TopPair.of (TopCat.ofHom i.hom.toContinuousMap) hi, hP⟩
    let d : (E.E n).obj (op (pointed.obj X)) ⟶ (E.E (n + 1)).obj (op P) :=
      (E.E n).map (ambientπ.app (pointed.obj X)).op ≫ (E.δ n).app (op P)
    (ComposableArrows.mk₂ ((E.E n).map (pointedToPair i hi hP).op)
        ((E.E n).map (pointed.map i).op)).Exact ∧
      (ComposableArrows.mk₂ ((E.E n).map (pointed.map i).op) d).Exact ∧
      (ComposableArrows.mk₂ d ((E.E (n + 1)).map (pointedToPair i hi hP).op)).Exact := by
  intro P d
  let T : CWTriple.{u} := ⟨basedTopTriple i hi, (TopTriple.isCWTriple_iff _).2
    ⟨(pointed.obj X).property,
      TopPair.isCWPair.prop_of_iso (basedTotalIso i hi).symm (pointed.obj Y).property, hP⟩⟩
  let e : totalPair.obj T ≅ pointed.obj Y := ObjectProperty.isoMk _ (basedTotalIso i hi)
  -- The maps of ambient spaces agree by definition.
  have h₁ : e.hom ≫ pointedToPair i hi hP = totalToOuter.app T :=
    ObjectProperty.hom_ext _ <| .trans (TopPair.hom_ext_of_fst _ rfl) (totalToOuter_app_hom T).symm
  have h₂ : innerToTotal.app T ≫ e.hom = pointed.map i :=
    ObjectProperty.hom_ext _ <| (congrArg (· ≫ e.hom.hom) (innerToTotal_app_hom T)).trans <|
      TopPair.hom_ext_of_fst _ rfl
  have k₁ (m) : (E.E m).map (pointedToPair i hi hP).op ≫ (E.E m).map e.hom.op =
      (E.E m).map (totalToOuter.app T).op :=
    ((E.E m).map_comp _ _).symm.trans (congrArg (fun f ↦ (E.E m).map (Quiver.Hom.op f)) h₁)
  have k₂ : (E.E n).map e.hom.op ≫ (E.E n).map (innerToTotal.app T).op =
      (E.E n).map (pointed.map i).op :=
    ((E.E n).map_comp _ _).symm.trans (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f)) h₂)
  have hd : d = (E.tripleδ n).app (op T) := by
    rw [tripleδ_app]
    exact congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f) ≫ (E.δ n).app (op P))
      (outerSubspaceToInner_app T).symm
  refine ⟨ComposableArrows.exact_mk₂_of_iso (E.exact_triple_total n T) (Iso.refl _)
      ((E.E n).mapIso e.op) (Iso.refl _) ((k₁ n).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans k₂.symm),
    ComposableArrows.exact_mk₂_of_iso (E.exact_triple_inner n T) ((E.E n).mapIso e.op)
      (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans k₂.symm)
      ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm)),
    ComposableArrows.exact_mk₂_of_iso (E.exact_triple_outer n T) (Iso.refl _) (Iso.refl _)
      ((E.E (n + 1)).mapIso e.op) ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm))
      ((k₁ (n + 1)).trans (Category.id_comp _).symm)⟩

end BasedTriple

/-! ### The suspension isomorphism -/

section Suspension

variable {C : Type*} [Category* C]

/-- `Eⁿ(X, *) = 0` if `X` is contractible relative to its basepoint. -/
lemma isZero_obj_pointed_of_homotopicRel [Preadditive C] (E : UnreducedCohomologyTheory.{u} C)
    (n : ℤ) (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory)
    (h : (ContinuousMap.id X.obj.carrier).HomotopicRel (.const _ X.obj.basepoint)
      {X.obj.basepoint}) : IsZero ((E.E n).obj (op (pointed.obj X))) := by
  let D : CWPair.{u} := ⟨TopPair.diag.obj (pointed.obj X).obj.snd,
    TopPair.isCWPair_diag (TopPair.isCWPair_ofTopCat_snd (pointed.obj X).property)⟩
  have : IsIso D.obj.map := inferInstanceAs (IsIso (𝟙 (pointed.obj X).obj.snd))
  let c : X ⟶ X := ObjectProperty.homMk ⟨.const _ X.obj.basepoint, rfl⟩
  let a : pointed.obj X ⟶ D := ObjectProperty.homMk
    (TopPair.ofHom (TopCat.ofHom (.const _ PUnit.unit)) (𝟙 _))
  let b : D ⟶ pointed.obj X := ObjectProperty.homMk (TopPair.ofHom (pointed.obj X).obj.map (𝟙 _))
  -- Both maps are constant at the basepoint on the ambient space.
  have hc : a ≫ b = pointed.map c := ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ rfl)
  have h' : (E.E n).map (𝟙 (pointed.obj X)).op = (E.E n).map (pointed.map c).op :=
    (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f)) (pointed.map_id X)).symm.trans <|
      E.map_eq_of_homotopic n <| TopPair.Homotopic.toTopPair_map (f := 𝟙 X.obj) (g := c.hom)
        ((BasedTopologicalSpace.Hom.toContinuousMap_id X.obj).symm ▸ h)
  refine (IsZero.iff_id_eq_zero _).2 (((E.E n).map_id _).symm.trans (h'.trans ?_))
  rw [← hc, op_comp, Functor.map_comp,
    (E.isZero_obj_of_isIso_map n D).eq_of_tgt ((E.E n).map b.op) 0, zero_comp]

/-- The map `Eⁿ(X, *) ⟶ Eⁿ(X) ⟶ Eⁿ⁺¹(CX, X)`, the connecting map of the triple `(CX, X, *)`. The
subspace of `CWPair.cone.obj X` is the ambient space of `CWPair.pointed.obj X` by definition. -/
def coneδ [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ) :
    pointed.op ⋙ E.E n ⟶ cone.op ⋙ E.E (n + 1) where
  app X := (E.E n).map (ambientπ.app (pointed.obj X.unop)).op ≫ (E.δ n).app (op (cone.obj X.unop))
  naturality X Y g := by
    have h : (E.E n).map (pointed.map g.unop).op ≫
        (E.E n).map (ambientπ.app (pointed.obj Y.unop)).op =
          (E.E n).map (ambientπ.app (pointed.obj X.unop)).op ≫
            (E.E n).map (subspace.map (cone.map g.unop)).op :=
      ((E.E n).map_comp _ _).symm.trans <| (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f))
        (ambientπ.naturality (pointed.map g.unop)).symm).trans ((E.E n).map_comp _ _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((E.δ n).naturality (cone.map g.unop).op)

lemma coneδ_app [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategoryᵒᵖ) :
    (E.coneδ n).app X = (E.E n).map (ambientπ.app (pointed.obj X.unop)).op ≫
      (E.δ n).app (op (cone.obj X.unop)) := (rfl)

variable [Abelian C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

/-- `Eⁿ(X, *) ⟶ Eⁿ⁺¹(CX, X)` is an isomorphism, since the cone is contractible. -/
instance isIso_coneδ : IsIso (E.coneδ n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun X ↦ ?_
  let i : X.unop ⟶ pointedCone X.unop := ObjectProperty.homMk
    (BasedTopologicalSpace.reducedMappingCone.incl (.id X.unop.obj))
  have hz (m) := E.isZero_obj_pointed_of_homotopicRel m (pointedCone X.unop)
    (BasedTopologicalSpace.reducedMappingCone.homotopicRel_id_const X.unop.obj)
  obtain ⟨-, h₁, h₂⟩ := exact_basedTriple i (isEmbedding_incl_cone X.unop.property)
    (isCWPair_cone X.unop.property) E n
  have : Mono ((E.coneδ n).app X) := (h₁.exact 0).mono_g ((hz n).eq_of_src _ _)
  have : Epi ((E.coneδ n).app X) := (h₂.exact 0).epi_f ((hz (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- A map of CW pairs which induces an isomorphism of the quotients induces isomorphisms of the
relative groups. -/
lemma isIso_map_of_isIso_quotient_map {P Q : CWPair.{u}} (f : P ⟶ Q) [IsIso (quotient.map f)] :
    IsIso ((E.E n).map f.op) := by
  have : IsIso ((quotient ⋙ pointed).map f) := inferInstanceAs (IsIso (pointed.map _))
  exact (NatIso.isIso_map_iff (E.quotientIso n) f.op).1
    (inferInstanceAs (IsIso ((E.E n).map ((quotient ⋙ pointed).map f).op)))

instance isIso_whiskerRight_coneCollapse :
    IsIso (Functor.whiskerRight (NatTrans.op coneCollapse.{u}) (E.E n)) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun X ↦
    have := isIso_quotient_map_coneCollapse X.unop
    E.isIso_map_of_isIso_quotient_map n (coneCollapse.app X.unop)

/-- The suspension isomorphism `Eⁿ(X, *) ≅ Eⁿ⁺¹(CX, X) ≅ Eⁿ⁺¹(ΣX, *)` of a pointed CW complex, for
the collapse `(CX, X) ⟶ (ΣX, *)`, `(t, x) ↦ [x, 1 - t]`, natural in based maps. -/
def pointedSuspensionIso : pointed.op ⋙ E.E n ≅
    (BasedTopologicalSpace.isPointedCW.reducedSuspension ⋙ pointed).op ⋙ E.E (n + 1) :=
  asIso (E.coneδ n) ≪≫
    (asIso (Functor.whiskerRight (NatTrans.op coneCollapse.{u}) (E.E (n + 1)))).symm

/-- The suspension isomorphism followed by the pullback along `(CX, X) ⟶ (ΣX, *)` is the connecting
map of the triple `(CX, X, *)`, with no sign. -/
@[reassoc]
theorem pointedSuspensionIso_hom_app_comp_map_coneCollapse
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.pointedSuspensionIso n).hom.app (op X) ≫ (E.E (n + 1)).map (coneCollapse.app X).op =
      (E.coneδ n).app (op X) := by
  have h : (E.pointedSuspensionIso n).hom ≫
      Functor.whiskerRight (NatTrans.op coneCollapse.{u}) (E.E (n + 1)) = E.coneδ n := by
    simp [pointedSuspensionIso]
  exact congr($(h).app (op X))

end Suspension

/-! ### The reduced theory -/

section Reduced

variable {C : Type*} [Category* C]

/-- The functor `X ↦ Eⁿ(X, *)` on the pointed homotopy category of pointed CW complexes. -/
@[expose] def reducedE [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ) :
    PointedCWHomotopyCat.{u}ᵒᵖ ⥤ C :=
  PointedCWHomotopyCat.descend (pointed.op ⋙ E.E n) fun _ _ _ _ h ↦
    E.map_eq_of_homotopic n (homotopic_pointed_map h)

lemma reducedE_map_quotient_map [HasZeroMorphisms C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)
    {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (E.reducedE n).map (PointedCWHomotopyCat.quotient.map f).op = (E.E n).map (pointed.map f).op :=
  PointedCWHomotopyCat.descend_map_quotient_map _ _ f

variable [Abelian C] (E : UnreducedCohomologyTheory.{u} C) (n : ℤ)

private lemma pointedSuspensionIso_naturality {X Y : PointedCWHomotopyCat.{u}} (f : X ⟶ Y) :
    (E.reducedE n).map f.op ≫ (E.pointedSuspensionIso n).hom.app (op X.underlying) =
      (E.pointedSuspensionIso n).hom.app (op Y.underlying) ≫
        (E.reducedE (n + 1)).map (PointedCWHomotopyCat.reducedSuspension.map f).op := by
  obtain ⟨g, rfl⟩ := PointedCWHomotopyCat.quotient.map_surjective (X := X.underlying)
    (Y := Y.underlying) f
  have h := E.reducedE_map_quotient_map (n + 1)
    (BasedTopologicalSpace.isPointedCW.reducedSuspension.map g)
  refine (congrArg (· ≫ _) (E.reducedE_map_quotient_map n g)).trans ?_
  exact ((E.pointedSuspensionIso n).hom.naturality g.op).trans (congrArg (_ ≫ ·) h.symm)

/-- The suspension isomorphisms `Eⁿ(X, *) ≅ Eⁿ⁺¹(ΣX, *)` as a natural isomorphism on the pointed
homotopy category. -/
def reducedSuspensionIso :
    E.reducedE n ≅ PointedCWHomotopyCat.reducedSuspension.op ⋙ E.reducedE (n + 1) :=
  NatIso.ofComponents (fun X ↦ (E.pointedSuspensionIso n).app (op X.unop.underlying))
    fun f ↦ E.pointedSuspensionIso_naturality n f.unop

lemma reducedSuspensionIso_hom_app (X : PointedCWHomotopyCat.{u}ᵒᵖ) :
    (E.reducedSuspensionIso n).hom.app X =
      (E.pointedSuspensionIso n).hom.app (op X.unop.underlying) := (rfl)

/-- The natural isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)` induced by the collapse, with the left side
as a functor through the pointed homotopy category. -/
def homotopyQuotientIso : homotopyQuotient.op ⋙ E.reducedE n ≅ E.E n :=
  NatIso.ofComponents (fun X ↦ (E.quotientIso n).app X) fun f ↦
    (congrArg (· ≫ _) (E.reducedE_map_quotient_map n (quotient.map f.unop))).trans
      ((E.quotientIso n).hom.naturality f)

lemma homotopyQuotientIso_hom_app (X : CWPair.{u}ᵒᵖ) :
    (E.homotopyQuotientIso n).hom.app X = (E.E n).map (quotientAdjunction.unit.app X.unop).op :=
  E.quotientIso_hom_app n X

/-- For a pair `(X, *)` the map `Eⁿ(X, *) ⟶ Eⁿ(X/*, *) ⟶ Eⁿ(X, *)` is the identity. -/
@[reassoc]
lemma reducedE_map_counit_comp_homotopyQuotientIso_hom_app
    (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (E.reducedE n).map (PointedCWHomotopyCat.quotient.map (quotientAdjunction.counit.app X)).op ≫
      (E.homotopyQuotientIso n).hom.app (op (pointed.obj X)) = 𝟙 _ :=
  (congrArg₂ (· ≫ ·) (E.reducedE_map_quotient_map n _) (E.homotopyQuotientIso_hom_app n _)).trans <|
    ((E.E n).map_comp _ _).symm.trans <| (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f))
      (quotientAdjunction.right_triangle_components X)).trans ((E.E n).map_id _)

private theorem exact_reduced_pairQuotient (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    (ComposableArrows.mk₂ ((E.reducedE n).map (PointedCWHomotopyCat.pairQuotientπ X A hA).op)
      ((E.reducedE n).map (PointedCWHomotopyCat.ofSubcomplexι X A hA).op)).Exact := by
  let Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory :=
    ⟨X, BasedTopologicalSpace.isPointedCW_of_cwComplex X Fact.out⟩
  let B : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory :=
    ⟨_, BasedTopologicalSpace.isPointedCW_ofSubset X Fact.out A hA⟩
  let i : B ⟶ Y := ObjectProperty.homMk ⟨⟨Subtype.val, continuous_subtypeVal⟩, rfl⟩
  have hi' : i.hom = BasedTopologicalSpace.ofSubsetι X hA :=
    BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦
      (BasedTopologicalSpace.ofSubsetι_apply X hA x).symm)
  let P : CWPair.{u} := ofSubcomplex (TopCat.of X.carrier) A
  let p : Y ⟶ quotient.obj P := ObjectProperty.homMk (BasedTopologicalSpace.pairQuotientπ X hA)
  have hi : IsEmbedding (TopCat.ofHom i.hom.toContinuousMap) := .subtypeVal
  have h : pointedToPair i hi P.property ≫ quotientAdjunction.unit.app P = pointed.map p := by
    refine ObjectProperty.hom_ext _ (TopPair.hom_ext_of_fst _ ?_)
    rw [ObjectProperty.FullSubcategory.comp_hom, quotientAdjunction_unit_app_hom]
    refine (congrArg (𝟙 _ ≫ ·) (TopPair.fst_pointedQuotientAdjunction_unit_app P.obj)).trans ?_
    exact (Category.id_comp _).trans (TopCat.ext fun x ↦
      (BasedTopologicalSpace.pairQuotientπ_apply X hA x).symm)
  refine ComposableArrows.exact_mk₂_of_iso (exact_basedTriple i hi P.property E n).1
    ((E.homotopyQuotientIso n).app (op P)) (Iso.refl _) (Iso.refl _) ?_ ?_
  · refine (Category.comp_id _).trans ((E.reducedE_map_quotient_map n p).trans ?_)
    refine .trans ?_ (congrArg (· ≫ _) (E.homotopyQuotientIso_hom_app n (op P)).symm)
    exact (congrArg (fun f ↦ (E.E n).map (Quiver.Hom.op f)) h.symm).trans ((E.E n).map_comp _ _)
  · refine (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)
    refine .trans ?_ (E.reducedE_map_quotient_map n i)
    exact congrArg (fun k ↦ (E.reducedE n).map (Quiver.Hom.op (PointedCWHomotopyCat.homMk k)))
      hi'.symm

private lemma exists_iso_of_isColimit_cofan {D : Type*} [Category* D] {ι : Type*} {A B : ι → D}
    (c : ∀ i, A i ≅ B i) {V W : D} {f : ∀ i, A i ⟶ V} {g : ∀ i, B i ⟶ W}
    (hf : IsColimit (Cofan.mk V f)) (hg : IsColimit (Cofan.mk W g)) :
    ∃ κ : V ≅ W, ∀ i, f i ≫ κ.hom = (c i).hom ≫ g i :=
  ⟨hf.coconePointsIsoOfNatIso hg (Discrete.natIso fun i ↦ c i.as), fun i ↦
    hf.comp_coconePointsIsoOfNatIso_hom hg (Discrete.natIso fun i ↦ c i.as) ⟨i⟩⟩

/-- The wedge axiom: `Eⁿ(⋁ᵢ Xᵢ, *)` is `Eⁿ` of the disjoint union of the pairs `(Xᵢ, *)`. -/
private theorem nonempty_isLimit_reduced_wedge {ι : Type u} (X : ι → PointedCWHomotopyCat.{u}) :
    Nonempty (IsLimit (Fan.mk ((E.reducedE n).obj (op (PointedCWHomotopyCat.wedge X)))
      fun i ↦ (E.reducedE n).map (PointedCWHomotopyCat.wedgeι X i).op)) := by
  let P (i : ι) : CWPair.{u} := pointed.obj (X i).underlying
  let c (i : ι) : homotopyQuotient.obj (P i) ≅ X i :=
    PointedCWHomotopyCat.quotient.mapIso (asIso (quotientAdjunction.counit.app (X i).underlying))
  obtain ⟨κ, hκ⟩ := exists_iso_of_isColimit_cofan c (homotopyQuotientSigmaIsColimit P)
    (PointedCWHomotopyCat.wedgeIsColimit X)
  let e : (E.reducedE n).obj (op (PointedCWHomotopyCat.wedge X)) ≅ (E.E n).obj (op (sigma P)) :=
    (E.reducedE n).mapIso κ.op ≪≫ (E.homotopyQuotientIso n).app (op (sigma P))
  refine ⟨IsLimit.ofIsoLimit (E.sigmaIsLimit n P) (Iso.symm (Fan.ext e fun i ↦ Eq.symm ?_))⟩
  have h₁ := (E.homotopyQuotientIso n).hom.naturality (sigmaι P i).op
  have h₂ : (E.reducedE n).map κ.hom.op ≫
      (E.reducedE n).map (homotopyQuotient.map (sigmaι P i)).op =
        (E.reducedE n).map (PointedCWHomotopyCat.wedgeι X i).op ≫
          (E.reducedE n).map (c i).hom.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hκ]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (E.reducedE_map_counit_comp_homotopyQuotientIso_hom_app n (X i).underlying)).trans ?_)
  exact Category.comp_id _

/-- **The reduced cohomology theory of an unreduced cohomology theory** `E`:
`Rⁿ(X) = Eⁿ(X, *)`. -/
@[expose, simps E suspensionIso]
def toReduced : ReducedCohomologyTheory.{u} C where
  E n := E.reducedE n
  suspensionIso n := E.reducedSuspensionIso n
  exact_pairQuotient n X _ _ _ A hA := by exact E.exact_reduced_pairQuotient n X A hA
  wedgeIsLimit n _ X := (by exact E.nonempty_isLimit_reduced_wedge n X : Nonempty _).some

variable {E} {F : UnreducedCohomologyTheory.{u} C} (φ : E ⟶ F)

/-- A morphism of theories commutes with `Eⁿ(X, *) ⟶ Eⁿ⁺¹(CX, X)`. -/
@[reassoc]
lemma Hom.coneδ_comm : E.coneδ n ≫ cone.op.whiskerLeft (φ.hom (n + 1)) =
    pointed.op.whiskerLeft (φ.hom n) ≫ F.coneδ n := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  simp only [NatTrans.comp_app, coneδ_app, Functor.whiskerLeft_app]
  refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (φ.comm_app n (op (cone.obj X.unop)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    ((φ.hom n).naturality (ambientπ.app (pointed.obj X.unop)).op)).trans (Category.assoc _ _ _)

/-- **A morphism of theories commutes with the suspension isomorphisms.** -/
theorem Hom.pointedSuspensionIso_comm : (E.pointedSuspensionIso n).hom ≫
    (BasedTopologicalSpace.isPointedCW.reducedSuspension ⋙ pointed).op.whiskerLeft
      (φ.hom (n + 1)) =
        pointed.op.whiskerLeft (φ.hom n) ≫ (F.pointedSuspensionIso n).hom := by
  have h (G : UnreducedCohomologyTheory.{u} C) : (G.pointedSuspensionIso n).hom ≫
      Functor.whiskerRight (NatTrans.op coneCollapse.{u}) (G.E (n + 1)) = G.coneδ n := by
    simp [pointedSuspensionIso]
  rw [← cancel_mono (Functor.whiskerRight (NatTrans.op coneCollapse.{u}) (F.E (n + 1))),
    Category.assoc, Category.assoc, h, ← Hom.coneδ_comm, ← h E, Category.assoc]
  exact congrArg (_ ≫ ·) (NatTrans.ext (funext fun X ↦
    ((φ.hom (n + 1)).naturality (coneCollapse.app X.unop).op).symm))

variable (C) in
/-- The passage from unreduced to reduced cohomology theories, as a functor. -/
@[expose, simps obj]
def toReducedFunctor : UnreducedCohomologyTheory.{u} C ⥤ ReducedCohomologyTheory.{u} C where
  obj E := E.toReduced
  map φ :=
    { hom n :=
        { app X := (φ.hom n).app (op (pointed.obj X.unop.underlying))
          naturality _ _ _ := (φ.hom n).naturality _ }
      comm n := NatTrans.ext (funext fun X ↦ by
        exact congr($(Hom.pointedSuspensionIso_comm n φ).app (op X.unop.underlying))) }
  map_id _ := ReducedCohomologyTheory.hom_ext fun _ ↦ rfl
  map_comp _ _ := ReducedCohomologyTheory.hom_ext fun _ ↦ rfl

@[simp]
lemma toReducedFunctor_map_hom_app {E F : UnreducedCohomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ)
    (X : PointedCWHomotopyCat.{u}ᵒᵖ) : (((toReducedFunctor C).map φ).hom n).app X =
      (φ.hom n).app (op (pointed.obj X.unop.underlying)) :=
  (rfl)

end Reduced

end UnreducedCohomologyTheory

end TauCeti
