/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.ExtendByZero
public import TauCeti.Geometry.Manifold.Bordism.Relative.Exact
import TauCeti.Algebra.Category.Grp.Products
import TauCeti.Algebra.Homology.ShortComplex.Ab
import TauCeti.Geometry.Manifold.Bordism.Relative.DisjointUnion
import TauCeti.Geometry.Manifold.Bordism.Relative.Isomorphism
import TauCeti.Geometry.Manifold.Bordism.Relative.Subcomplex

/-!
# Unoriented bordism as a homology theory

The unoriented bordism groups `𝔑ₙ(X, A)` of CW pairs form an unreduced homology theory
`TauCeti.unorientedBordismTheory`, with value zero in negative degrees. The connecting map takes a
compact manifold over `(X, A)` to its boundary over `A`.

In the category of topological pairs a pair is an embedding `A ⟶ X`. Its bordism group is that of
`X` relative to the image of `A`, and the functor and the connecting map are defined for all
topological pairs. Only excision for two subcomplexes needs a CW structure.

## Main definitions

* `TauCeti.RelBordismGroup.pairFunctor`: the functor `(X, A) ↦ 𝔑ₙ(X, A)` on topological pairs.
* `TauCeti.RelBordismGroup.pairBoundary`: the natural connecting map `𝔑ₙ₊₁(X, A) ⟶ 𝔑ₙ(A, ∅)`.
* `TauCeti.unorientedBordismTheory`: unoriented bordism as a homology theory on CW pairs.
* `TauCeti.unorientedBordismTheoryObjEquiv`, `TauCeti.unorientedBordismTheoryAbsoluteEquiv`: its
  values on `(X, A)` and on `(X, ∅)` in degree `n ≥ 0` are the bordism groups of the pair and of
  `X`.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  (5.6) and (5.7), pp. 12–13, for the exact sequence of a pair and excision.
* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), for the additivity axiom.
-/

public section

noncomputable section

open scoped DirectSum
open CategoryTheory Limits Function Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace RelBordismGroup

variable (n : ℕ)

/-- The functor `(X, A) ↦ 𝔑ₙ(X, A)` on topological pairs. The value on an embedding `A ⟶ X` is the
bordism group of `X` relative to the image. -/
@[expose] def pairFunctor : TopPair.{u} ⥤ AddCommGrpCat.{u + 1} where
  obj P := .of (RelBordismGroup.{u} n P.fst (range P.map))
  map f := AddCommGrpCat.ofHom (map (TopPair.Hom.fst f).hom (TopPair.mapsTo_range_map f))
  map_id P := by
    ext a
    exact DFunLike.congr_fun (map_id _) a
  map_comp f g := by
    ext a
    exact DFunLike.congr_fun
      (map_comp _ (TopPair.mapsTo_range_map g) _ (TopPair.mapsTo_range_map f)) a

/-- The inverse of the homeomorphism from the subspace of a topological pair to its image. -/
private def ofRange (P : TopPair.{u}) : C(range P.map, P.snd) :=
  ⟨P.isEmbedding_map.toHomeomorph.symm, P.isEmbedding_map.toHomeomorph.symm.continuous⟩

private theorem map_ofRange (P : TopPair.{u}) (x : range P.map) : P.map (ofRange P x) = x :=
  congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply x)

/-- The bordism group of a space is that of the pair with the empty subspace. -/
def absoluteEquiv (X : TopCat.{u}) :
    BordismGroup.{u} n X ≃+ RelBordismGroup.{u} n X (range (TopPair.ofTopCat X).map) :=
  .ofBijective (ofAbsolute n _) (ofAbsolute_bijective (range_eq_empty (ι := PEmpty) _))

-- Not a `simp` lemma: `simp` rewrites the map of `TopPair.ofTopCat X` in the type of the left-hand
-- side, which is then not in simp normal form.
/-- The isomorphism `absoluteEquiv` is `ofAbsolute`. -/
theorem absoluteEquiv_apply (X : TopCat.{u}) (a : BordismGroup.{u} n X) :
    absoluteEquiv n X a = ofAbsolute n _ a := (rfl)

/-- The bordism group of the image of the subspace `A` of a pair is that of the pair `(A, ∅)`. -/
private def subspaceEquiv (P : TopPair.{u}) : BordismGroup.{u} n (range P.map) ≃+
    RelBordismGroup.{u} n P.snd (range (TopPair.ofTopCat P.snd).map) :=
  (AddEquiv.ofBijective (BordismGroup.map (ofRange P)) (BordismGroup.map_bijective
    P.isEmbedding_map.toHomeomorph.symm.toHomotopyEquiv)).trans (absoluteEquiv n P.snd)

private theorem subspaceEquiv_apply (P : TopPair.{u}) (a : BordismGroup.{u} n (range P.map)) :
    subspaceEquiv n P a = ofAbsolute n _ (BordismGroup.map (ofRange P) a) := rfl

private theorem subspaceEquiv_boundary_map {P Q : TopPair.{u}} (f : P ⟶ Q)
    (a : RelBordismGroup.{u} (n + 1) P.fst (range P.map)) :
    subspaceEquiv n Q (boundary (map _ (TopPair.mapsTo_range_map f) a)) =
      map _ (TopPair.mapsTo_range_map (TopPair.incl.map (TopPair.Hom.snd f)))
        (subspaceEquiv n P (boundary a)) := by
  refine (congrArg _ (boundary_map _ (TopPair.mapsTo_range_map f) a)).trans ?_
  refine .trans ?_ (map_ofAbsolute _
    (TopPair.mapsTo_range_map (TopPair.incl.map (TopPair.Hom.snd f))) _).symm
  refine congrArg _ ((DFunLike.congr_fun (BordismGroup.map_comp _ _) _).symm.trans <|
    .trans ?_ (DFunLike.congr_fun (BordismGroup.map_comp _ _) _))
  congr 2
  ext x
  refine Q.isEmbedding_map.injective ((map_ofRange Q _).trans ?_)
  exact (congrArg (TopPair.Hom.fst f) (map_ofRange P x)).symm.trans (TopPair.Hom.w_apply f _).symm

/-- The connecting maps `𝔑ₙ₊₁(X, A) ⟶ 𝔑ₙ(A, ∅)` of topological pairs. They take a compact manifold
over `(X, A)` to its boundary. -/
def pairBoundary :
    pairFunctor.{u} (n + 1) ⟶ TopPair.proj₂ ⋙ TopPair.incl ⋙ pairFunctor n where
  app P := AddCommGrpCat.ofHom ((subspaceEquiv n P).toAddMonoidHom.comp boundary)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext (subspaceEquiv_boundary_map n f))

/-- The connecting map sends a class of `(X, A)` to its boundary, a class of the image of `A`,
followed by the identification of this image with `A`. -/
theorem pairBoundary_app_apply (P : TopPair.{u}) (r : C(range P.map, P.snd))
    (hr : ∀ x, P.map (r x) = x) (a : RelBordismGroup.{u} (n + 1) P.fst (range P.map)) :
    (pairBoundary n).app P a = ofAbsolute n _ (BordismGroup.map r (boundary a)) := by
  obtain rfl : ofRange P = r := ContinuousMap.ext fun x ↦
    P.isEmbedding_map.injective ((map_ofRange P x).trans (hr x).symm)
  rfl

/-! ### The axioms -/

variable (P : TopPair.{u})

/-- The inclusion `(A, ∅) ⟶ (X, ∅)` induces the map from the bordism group of the image of `A`. -/
private theorem map_incl_comp :
    ((pairFunctor.{u} n).map (TopPair.incl.map P.map)).hom.comp
      (subspaceEquiv n P).toAddMonoidHom = (absoluteEquiv n P.fst).toAddMonoidHom.comp
        (BordismGroup.map (.subtypeVal _)) := by
  ext a
  change RelBordismGroup.map _ (TopPair.mapsTo_range_map (TopPair.incl.map P.map))
    (ofAbsolute n _ (BordismGroup.map _ _)) = ofAbsolute n _ _
  refine (map_ofAbsolute _ _ _).trans (congrArg _
    ((DFunLike.congr_fun (BordismGroup.map_comp _ _) _).symm.trans ?_))
  congr 2
  ext x
  exact map_ofRange P x

/-- The map `(X, ∅) ⟶ (X, A)` induces `ofAbsolute`. -/
private theorem map_j_comp : ((pairFunctor.{u} n).map P.j).hom.comp
    (absoluteEquiv n P.fst).toAddMonoidHom = ofAbsolute n _ := by
  ext a
  exact (map_ofAbsolute _ (TopPair.mapsTo_range_map P.j) a).trans
    (congrArg _ (DFunLike.congr_fun BordismGroup.map_id a))

/-- **Exactness** of `𝔑ₙ(A) → 𝔑ₙ(X) → 𝔑ₙ(X, A)`. -/
theorem exact_pairFunctor_ambient :
    (ComposableArrows.mk₂ ((pairFunctor.{u} n).map (TopPair.incl.map P.map))
      ((pairFunctor n).map P.j)).Exact :=
  AddCommGrpCat.exact_mk₂_iff.2 <| .of_ladder_addEquiv_of_exact (e₁ := subspaceEquiv n P)
    (e₂ := absoluteEquiv n P.fst) (e₃ := .refl _) (f₂₃ := ofAbsolute n _) (map_incl_comp n P)
    (map_j_comp n P) exact_map_ofAbsolute

/-- **Exactness** of `𝔑ₙ₊₁(X, A) → 𝔑ₙ(A) → 𝔑ₙ(X)`. -/
theorem exact_pairBoundary_pairFunctor :
    (ComposableArrows.mk₂ ((pairBoundary.{u} n).app P)
      ((pairFunctor n).map (TopPair.incl.map P.map))).Exact :=
  AddCommGrpCat.exact_mk₂_iff.2 <| .of_ladder_addEquiv_of_exact (e₁ := .refl _)
    (e₂ := subspaceEquiv n P) (e₃ := absoluteEquiv n P.fst) (f₁₂ := boundary) rfl
    (map_incl_comp n P) exact_boundary_map

/-- **Exactness** of `𝔑ₙ₊₁(X) → 𝔑ₙ₊₁(X, A) → 𝔑ₙ(A)`. -/
theorem exact_pairFunctor_pairBoundary :
    (ComposableArrows.mk₂ ((pairFunctor.{u} (n + 1)).map P.j) ((pairBoundary n).app P)).Exact :=
  AddCommGrpCat.exact_mk₂_iff.2 <| .of_ladder_addEquiv_of_exact
    (e₁ := absoluteEquiv (n + 1) P.fst) (e₂ := .refl _) (f₁₂ := ofAbsolute (n + 1) _)
    (e₃ := subspaceEquiv n P) (map_j_comp (n + 1) P) rfl exact_ofAbsolute_boundary

/-- In dimension zero the map `𝔑₀(X) ⟶ 𝔑₀(X, A)` is an epimorphism. -/
theorem epi_pairFunctor_zero_map_j : Epi ((pairFunctor.{u} 0).map P.j) :=
  (AddCommGrpCat.epi_iff_surjective _).2 <| .of_comp (g := absoluteEquiv 0 P.fst) <| by
    have := ofAbsolute_surjective.{u} (A := range P.map)
    rwa [← map_j_comp] at this

/-- **Homotopy invariance** on topological pairs. -/
theorem pairFunctor_map_eq_of_homotopic {P Q : TopPair.{u}} {f g : P ⟶ Q}
    (h : TopPair.Homotopic f g) : (pairFunctor.{u} n).map f = (pairFunctor n).map g := by
  obtain ⟨H⟩ := h
  refine AddCommGrpCat.hom_ext (map_eq_of_homotopy _ _ H.fst ?_)
  rintro τ _ ⟨a, rfl⟩
  exact ⟨H.snd (τ, a), (H.w_apply' a τ).symm⟩

/-- **Excision** for a CW complex that is the union of two subcomplexes. -/
theorem isIso_pairFunctor_map_excision (X : TopCat.{u}) [T2Space X]
    [CWComplex (univ : Set X)] (A B : CWComplex.Subcomplex (univ : Set X))
    (h : (A : Set X) ∪ B = univ) :
    IsIso ((pairFunctor.{u} n).map (CWPair.excision A B).hom) := by
  have key (S : Set (A : Set X)) (T : Set X) (hS : S = Subtype.val ⁻¹' (B : Set X)) (hT : T = B)
      (f : C((A : Set X), X)) (hf : ∀ x, f x = x) (hm : MapsTo f S T) :
      Bijective (map.{u} (n := n) f hm) := by
    subst hS hT
    obtain rfl : f = .subtypeVal _ := ContinuousMap.ext hf
    convert mapSubtype_bijective_of_subcomplexes.{u} (n := n) ((union_comm _ _).trans h) using 1
    funext a
    induction a with | _ s
    exact (map_mk _ hm s).trans (mapSubtype_mk s).symm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  refine key _ _ ?_ TopPair.range_ofSubset_map _ (CWPair.excision_hom_fst_apply A B) _
  exact (TopPair.range_ofInclusion_map _).trans (Set.ext fun x ↦ and_iff_right x.property)

/-- **Additivity** on topological pairs: disjoint unions go to coproducts. -/
def pairFunctorSigmaIsColimit {ι : Type u} (P : ι → TopPair.{u}) :
    IsColimit (Cofan.mk ((pairFunctor.{u} n).obj (TopPair.sigma P))
      fun i ↦ (pairFunctor n).map (TopPair.sigmaι P i)) := by
  classical
  have h : univ.sigma (fun i ↦ range (P i).map) = range (TopPair.sigma P).map :=
    Set.ext fun _ ↦ (and_iff_right (mem_univ _)).trans (TopPair.mem_range_sigma_map P).symm
  let G (i : ι) : AddCommGrpCat.{u + 1} := (pairFunctor.{u} n).obj (P i)
  let e : (⨁ i, G i) ≃+ (pairFunctor.{u} n).obj (TopPair.sigma P) :=
    (sigmaEquiv n fun i ↦ range (P i).map).trans
      (homeomorphEquiv (.refl _) fun x ↦ (Set.ext_iff.1 h x).symm)
  refine IsColimit.ofIsoColimit (AddCommGrpCat.directSumCofanIsColimit.{u, u + 1} G)
    (Cofan.ext e.toAddCommGrpIso fun i ↦ ?_)
  ext a
  refine (congrArg _ (sigmaEquiv_of (A := fun i ↦ range (P i).map) i a)).trans ?_
  exact (homeomorphEquiv_apply _ _ _).trans (map_map (fun _ ↦ rfl) a)

end RelBordismGroup

open RelBordismGroup

/-- **Unoriented bordism is a homology theory.** The unreduced homology theory on CW pairs with
value `𝔑ₙ(X, A)` in degree `n ≥ 0` and zero in negative degrees. The connecting map is the
boundary. The manifolds are in the universe of the spaces. -/
@[expose] def unorientedBordismTheory : UnreducedHomologyTheory.{u} AddCommGrpCat.{u + 1} :=
  .extendByZero (fun n ↦ ObjectProperty.ι _ ⋙ pairFunctor.{u} n)
    (fun n ↦ (ObjectProperty.ι _).whiskerLeft (pairBoundary n))
    (homotopy := fun n ↦ pairFunctor_map_eq_of_homotopic n)
    (ambient := fun n X ↦ by
      have := exact_pairFunctor_ambient n X.obj
      rwa [← CWPair.subspaceι_app_hom, ← CWPair.ambientπ_app_hom] at this)
    (subspace := fun n X ↦ by
      have := exact_pairBoundary_pairFunctor n X.obj
      rwa [← CWPair.subspaceι_app_hom] at this)
    (pair := fun n X ↦ by
      have := exact_pairFunctor_pairBoundary n X.obj
      rwa [← CWPair.ambientπ_app_hom] at this)
    (epi := fun X ↦ by
      have := epi_pairFunctor_zero_map_j X.obj
      rwa [← CWPair.ambientπ_app_hom] at this)
    (excision := fun n ↦ isIso_pairFunctor_map_excision n)
    (sigma := fun n _ X ↦ pairFunctorSigmaIsColimit n fun i ↦ (X i).obj)

/-- In degree `n ≥ 0` the value of `unorientedBordismTheory` on `(X, A)` is the bordism group of `X`
relative to the image of `A`. -/
def unorientedBordismTheoryObjEquiv (n : ℕ) (P : CWPair.{u}) :
    (unorientedBordismTheory.E n).obj P ≃+ RelBordismGroup.{u} n P.obj.fst (range P.obj.map) :=
  .refl _

/-- In degree `n ≥ 0` a map of pairs induces the homomorphism `RelBordismGroup.map`. -/
theorem unorientedBordismTheoryObjEquiv_map (n : ℕ) {P Q : CWPair.{u}} (f : P ⟶ Q)
    (a : (unorientedBordismTheory.E n).obj P) :
    unorientedBordismTheoryObjEquiv n Q ((unorientedBordismTheory.E n).map f a) =
      map (TopPair.Hom.fst f.hom).hom (TopPair.mapsTo_range_map f.hom)
        (unorientedBordismTheoryObjEquiv n P a) := (rfl)

/-- In degree `n ≥ 0` the connecting map takes a class of `(X, A)` to its boundary, a class of the
image of `A`, followed by the inverse `r` of the homeomorphism from `A` to its image. -/
theorem unorientedBordismTheoryObjEquiv_δ (n : ℕ) (P : CWPair.{u})
    (r : C(range P.obj.map, P.obj.snd)) (hr : ∀ x, P.obj.map (r x) = x)
    (a : (unorientedBordismTheory.E (n + 1 : ℕ)).obj P) :
    unorientedBordismTheoryObjEquiv n (CWPair.subspace.obj P)
        ((unorientedBordismTheory.δ n).app P a) =
      ofAbsolute n _ (BordismGroup.map r (boundary (unorientedBordismTheoryObjEquiv _ P a))) :=
  pairBoundary_app_apply n P.obj r hr a

/-- The value of `unorientedBordismTheory` on `(X, ∅)` in degree `n ≥ 0` is the bordism group of
`X`. -/
def unorientedBordismTheoryAbsoluteEquiv (n : ℕ) (X : TopCat.{u}) [T2Space X]
    [CWComplex (univ : Set X)] :
    (unorientedBordismTheory.E n).obj (CWPair.absolute X) ≃+ BordismGroup.{u} n X :=
  (unorientedBordismTheoryObjEquiv n _).trans (absoluteEquiv n X).symm

/-- Unoriented bordism vanishes in negative degrees. -/
theorem isZero_unorientedBordismTheory_of_neg {n : ℤ} (hn : n < 0) (P : CWPair.{u}) :
    IsZero ((unorientedBordismTheory.E n).obj P) :=
  UnreducedHomologyTheory.isZero_extendE_of_neg hn P

end TauCeti
