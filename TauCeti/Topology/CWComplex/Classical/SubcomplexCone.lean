/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Topology.CWComplex.Classical.Cylinder
import TauCeti.Topology.CWComplex.Classical.PairQuotient
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Homotopy.Quotient
import TauCeti.Topology.Maps.IsEmpty

/-!
# Attaching a cone to a CW complex along a subcomplex

Let `A` be a subcomplex of a Hausdorff CW complex `X`. The space `X ∪ CA` obtained by attaching to
`X` the cone on `A` is a CW complex, in which `X` and the cone are subcomplexes with union the whole
space and intersection `A`, and the cone is contractible
(`TauCeti.exists_cwComplex_union_contractible`). For `A` empty the cone is a point, disjoint from
`X`.

So every CW pair `(X, A)` is obtained by excision from a pair `(W, K)` with `K` contractible, for
which the quotient map `W → W/K` is a homotopy equivalence
(`TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv`). This is how the relative groups
`E(X, A)` of a homology or cohomology theory are compared with those of the quotient `X/A`.

The space is constructed by attaching the cylinder `A × [0, 1]` to the disjoint union of `X` and a
point, the apex of the cone.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (cell complexes and
  cones) and Section 2.1 (the use of `X ∪ CA` for the homology of `X/A`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex unitInterval

namespace TauCeti

/-! ### The attached cone -/

section Cone

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two ends of the cylinder `A × [0, 1]`, in the form of the base of
`TauCeti.relCWComplexCylinder`. -/
private abbrev ends (A : Set X) : Set (X × I) := A ×ˢ {0, 1} ∪ ∅ ×ˢ univ

omit [TopologicalSpace X] in
private lemma mem_ends {A : Set X} {d : X × I} :
    d ∈ ends A ↔ d.1 ∈ A ∧ (d.2 = 0 ∨ d.2 = 1) := by simp [ends]

omit [TopologicalSpace X] in
private lemma ends_subset (A : Set X) : ends A ⊆ A ×ˢ univ :=
  fun _ hd ↦ ⟨(mem_ends.1 hd).1, mem_univ _⟩

private lemma isClosed_setOf_eq (A : Set X) (t : I) : IsClosed {d : ends A | d.val.2 = t} :=
  isClosed_eq (by fun_prop) continuous_const

/-- The attaching map of the cylinder: `p` on `A × {0}` and constant at the apex `y₀` on
`A × {1}`. -/
private def attach (A : Set X) (p : C(X, Y)) (y₀ : Y) : C(ends A, Y) where
  toFun d := open scoped Classical in if d.val.2 = 0 then p d.val.1 else y₀
  continuous_toFun := by
    classical
    have h : {d : ends A | d.val.2 = 0}ᶜ = {d : ends A | d.val.2 = 1} := by
      ext d
      obtain h | h := (mem_ends.1 d.property).2 <;> simp [h]
    have hc : IsClopen {d : ends A | d.val.2 = 0} :=
      ⟨isClosed_setOf_eq A 0, isClosed_compl_iff.1 (h ▸ isClosed_setOf_eq A 1)⟩
    exact Continuous.if (by simp [hc.frontier_eq]) (by fun_prop) continuous_const

variable {A : Set X} {p : C(X, Y)} {y₀ : Y}

private lemma attach_of_eq_zero {d : ends A} (hd : d.val.2 = 0) : attach A p y₀ d = p d.val.1 :=
  ite_eq_left hd

private lemma attach_of_eq_one {d : ends A} (hd : d.val.2 = 1) : attach A p y₀ d = y₀ :=
  ite_eq_right (by simp [hd])

/-- The attaching map identifies only the points of `A × {1}`. -/
private lemma attach_eq_iff (hp : Function.Injective p) (h₀ : y₀ ∉ range p) {d e : ends A} :
    attach A p y₀ d = attach A p y₀ e ↔ d = e ∨ d.val.2 = 1 ∧ e.val.2 = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain hd | hd := (mem_ends.1 d.property).2 <;> obtain he | he := (mem_ends.1 e.property).2
    · rw [attach_of_eq_zero hd, attach_of_eq_zero he] at h
      exact .inl (Subtype.ext (Prod.ext (hp h) (hd.trans he.symm)))
    · rw [attach_of_eq_zero hd, attach_of_eq_one he] at h
      exact (h₀ ⟨_, h⟩).elim
    · rw [attach_of_eq_one hd, attach_of_eq_zero he] at h
      exact (h₀ ⟨_, h.symm⟩).elim
    · exact .inr ⟨hd, he⟩
  · rintro (rfl | ⟨hd, he⟩)
    · rfl
    · rw [attach_of_eq_one hd, attach_of_eq_one he]

private lemma isClosedMap_attach [T1Space Y] (hA : IsClosed A) (hp : IsClosedMap p) :
    IsClosedMap (attach A p y₀) := by
  intro Z hZ
  have hD : IsClosed (ends A) := (hA.prod (Set.toFinite _).isClosed).union (by simp)
  have hZ' : Z = (Z ∩ {d | d.val.2 = 0}) ∪ (Z ∩ {d | d.val.2 = 1}) := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun d _ ↦ (mem_ends.1 d.property).2).symm
  rw [hZ', image_union]
  refine .union ?_ (Set.Subsingleton.isClosed ?_)
  · have h : attach A p y₀ '' (Z ∩ {d | d.val.2 = 0}) =
        p '' (Prod.fst '' (Subtype.val '' (Z ∩ {d | d.val.2 = 0}))) := by
      rw [image_image, image_image]
      exact image_congr fun d hd ↦ attach_of_eq_zero hd.2
    rw [h]
    exact hp _ (isClosedMap_fst_of_compactSpace _
      (hD.isClosedMap_subtypeVal _ (hZ.inter (isClosed_setOf_eq A 0))))
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
    rw [attach_of_eq_one hd.2, attach_of_eq_one he.2]

/-- The square attaching the cylinder on `A` to `Y` along `TauCeti.attach`, with corner `P`. -/
private abbrev IsConeSquare (A : Set X) (p : C(X, Y)) (y₀ : Y) {P : TopCat.{u}}
    (i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P) (j : TopCat.of Y ⟶ P) : Prop :=
  IsPushout (TopCat.ofHom (ContinuousMap.inclusion (ends_subset A))) (TopCat.ofHom (attach A p y₀))
    i j

private lemma inl_eq_inr_iff {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    (c : (A ×ˢ (univ : Set I) : Set (X × I))) (y : Y) :
    i c = j y ↔ ∃ hc : c.val ∈ ends A, attach A p y₀ ⟨c.val, hc⟩ = y := by
  refine (TopCat.inl_eq_inr_iff_of_isPushout h (inclusion_injective (ends_subset A)) c y).trans
    ⟨?_, fun ⟨hc, hy⟩ ↦ ⟨⟨c.val, hc⟩, rfl, hy⟩⟩
  rintro ⟨d, rfl, rfl⟩
  exact ⟨d.property, rfl⟩

/-- The map of the cylinder to the cone identifies only the points of `A × {1}`. -/
private lemma inl_eq_inl_iff {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    (hp : Function.Injective p) (h₀ : y₀ ∉ range p)
    (c e : (A ×ˢ (univ : Set I) : Set (X × I))) :
    i c = i e ↔ c = e ∨ c.val.2 = 1 ∧ e.val.2 = 1 := by
  have hj := TopCat.injective_of_isPushout h.flip (inclusion_injective (ends_subset A))
  have hends (c : (A ×ˢ (univ : Set I) : Set (X × I))) (hc : c.val.2 = 1) : i c = j y₀ :=
    (inl_eq_inr_iff h c y₀).2 ⟨mem_ends.2 ⟨c.property.1, .inr hc⟩, attach_of_eq_one hc⟩
  refine ⟨fun hce ↦ ?_, ?_⟩
  · by_cases hc : c.val ∈ ends A <;> by_cases he : e.val ∈ ends A
    · have := hj <| ((inl_eq_inr_iff h c _).2 ⟨hc, rfl⟩).symm.trans <|
        hce.trans ((inl_eq_inr_iff h e _).2 ⟨he, rfl⟩)
      obtain h | h := (attach_eq_iff hp h₀).1 this
      exacts [.inl (Subtype.ext (congrArg (fun d : ends A ↦ d.val) h)), .inr h]
    · obtain ⟨he', -⟩ := (inl_eq_inr_iff h e _).1 <|
        hce.symm.trans ((inl_eq_inr_iff h c _).2 ⟨hc, rfl⟩)
      exact (he he').elim
    · obtain ⟨hc', -⟩ := (inl_eq_inr_iff h c _).1 <|
        hce.trans ((inl_eq_inr_iff h e _).2 ⟨he, rfl⟩)
      exact (hc hc').elim
    · refine .inl (Types.injOn_compl_range_of_isPushout ((forget TopCat).map_isPushout h.flip)
        ?_ ?_ hce)
      · rintro ⟨d, rfl⟩; exact hc d.property
      · rintro ⟨d, rfl⟩; exact he d.property
  · rintro (rfl | ⟨hc, he⟩)
    · rfl
    · exact (hends c hc).trans (hends e he).symm

private lemma isClosedMap_inl {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    [T1Space Y] (hA : IsClosed A) (hp : IsClosedEmbedding p)
    (h₀ : y₀ ∉ range p) : IsClosedMap i := by
  intro Z hZ
  have hj : j ⁻¹' (i '' Z) = attach A p y₀ '' (inclusion (ends_subset A) ⁻¹' Z) := by
    ext y
    constructor
    · rintro ⟨c, hc, hy⟩
      obtain ⟨hcD, rfl⟩ := (inl_eq_inr_iff h c y).1 hy
      exact ⟨⟨c.val, hcD⟩, hc, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, hd, (inl_eq_inr_iff h _ _).2 ⟨d.property, rfl⟩⟩
  have hi : i ⁻¹' (i '' Z) = Z ∪ {c | c.val.2 = 1 ∧ ∃ e ∈ Z, e.val.2 = 1} := by
    ext c
    constructor
    · rintro ⟨e, he, hce⟩
      obtain rfl | ⟨h₁, h₂⟩ := (inl_eq_inl_iff h hp.injective h₀ e c).1 hce
      exacts [.inl he, .inr ⟨h₂, e, he, h₁⟩]
    · rintro (hc | ⟨hc, e, he, he'⟩)
      exacts [⟨c, hc, rfl⟩, ⟨e, he, (inl_eq_inl_iff h hp.injective h₀ e c).2 (.inr ⟨he', hc⟩)⟩]
  rw [TopCat.isClosed_iff_of_isPushout h, hi, hj]
  refine ⟨hZ.union (.inter (isClosed_eq (by fun_prop) continuous_const) isClosed_const),
    isClosedMap_attach hA hp.isClosedMap _ (hZ.preimage (continuous_inclusion _))⟩

private lemma inl_eq_apex_iff {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    (h₀ : y₀ ∉ range p) (c : (A ×ˢ (univ : Set I) : Set (X × I))) :
    i c = j y₀ ↔ c.val.2 = 1 := by
  rw [inl_eq_inr_iff h]
  constructor
  · rintro ⟨hc, hy⟩
    obtain hc' | hc' := (mem_ends.1 hc).2
    · rw [attach_of_eq_zero hc'] at hy
      exact (h₀ ⟨_, hy⟩).elim
    · exact hc'
  · exact fun hc ↦ ⟨mem_ends.2 ⟨c.property.1, .inr hc⟩, attach_of_eq_one hc⟩

private lemma inr_mem_cone_iff {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    (hp : Function.Injective p) (h₀ : y₀ ∉ range p) (x : X) :
    j (p x) ∈ insert (j y₀) (range i) ↔ x ∈ A := by
  constructor
  · rintro (hx | ⟨c, hc⟩)
    · exact (h₀ ⟨x, TopCat.injective_of_isPushout h.flip (inclusion_injective (ends_subset A))
        hx⟩).elim
    · obtain ⟨hcD, hc'⟩ := (inl_eq_inr_iff h c _).1 hc
      obtain h₁ | h₁ := (mem_ends.1 hcD).2
      · rw [attach_of_eq_zero h₁] at hc'
        exact hp hc' ▸ c.property.1
      · rw [attach_of_eq_one h₁] at hc'
        exact (h₀ ⟨x, hc'.symm⟩).elim
  · exact fun hx ↦ .inr ⟨⟨(x, 0), hx, mem_univ _⟩, (inl_eq_inr_iff h _ _).2
      ⟨mem_ends.2 ⟨hx, .inl rfl⟩, attach_of_eq_zero rfl⟩⟩

/-- The cone with its apex is contractible: `(a, s)` moves to `(a, max s t)` at time `t`. -/
private lemma contractibleSpace_cone {P : TopCat.{u}} {i : TopCat.of (A ×ˢ univ : Set (X × I)) ⟶ P}
    {j : TopCat.of Y ⟶ P} (h : IsConeSquare A p y₀ i j)
    [T1Space Y] [T1Space P] (hA : IsClosed A)
    (hp : IsClosedEmbedding p) (h₀ : y₀ ∉ range p) :
    ContractibleSpace (insert (j y₀) (range i) : Set P) := by
  let q : C((A ×ˢ (univ : Set I) : Set (X × I)) ⊕ PUnit.{u + 1},
      (insert (j y₀) (range i) : Set P)) :=
    ⟨Sum.elim (fun c ↦ ⟨i c, .inr ⟨c, rfl⟩⟩) fun _ ↦ ⟨j y₀, .inl rfl⟩, by fun_prop⟩
  have hq : IsQuotientMap q := by
    refine IsClosedMap.isQuotientMap ?_ q.continuous ?_
    · exact ((isClosedMap_inl h hA hp h₀).subtype_mk _).sumElim
        fun Z _ ↦ (Z.toFinite.image _).isClosed
    · rintro ⟨_, rfl | ⟨c, rfl⟩⟩
      exacts [⟨.inr ⟨⟩, rfl⟩, ⟨.inl c, rfl⟩]
  -- In the three steps `rfl` below, `q` is constant at the apex on the second summand.
  let F : q.Homotopy (.const _ ⟨j y₀, .inl rfl⟩) :=
    { toFun z := q (z.2.map (fun c ↦ ⟨(c.val.1, c.val.2 ⊔ z.1), c.property.1, mem_univ _⟩) id)
      continuous_toFun := by
        refine q.continuous.comp (Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1
          (continuous_sum_dom.2 ⟨?_, ?_⟩))
        · let r (z : I × (A ×ˢ (univ : Set I) : Set (X × I))) :
              (A ×ˢ (univ : Set I) : Set (X × I)) :=
            ⟨(z.2.val.1, z.2.val.2 ⊔ z.1), z.2.property.1, mem_univ _⟩
          exact continuous_inl.comp (by fun_prop : Continuous r)
        · exact continuous_inr.comp continuous_snd
      map_zero_left z := by
        obtain c | _ := z
        · exact congrArg (fun c ↦ q (.inl c)) (Subtype.ext (Prod.ext rfl (sup_bot_eq _)))
        · rfl
      map_one_left z := by
        obtain c | _ := z
        · exact Subtype.ext ((inl_eq_apex_iff h h₀ _).2 (sup_top_eq _))
        · rfl }
  refine (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨hq.liftHomotopy F (fun t x y hxy ↦ ?_)
    (g₀ := .id _) (g₁ := .const _ ⟨j y₀, .inl rfl⟩) (fun _ ↦ rfl) fun _ ↦ rfl⟩⟩
  -- Points with the same image are equal or lie in `A × {1}`, where the homotopy is constant.
  have hF (c : (A ×ˢ (univ : Set I) : Set (X × I))) (hc : c.val.2 = 1) :
      F (t, .inl c) = ⟨j y₀, .inl rfl⟩ :=
    Subtype.ext ((inl_eq_apex_iff h h₀ _).2 (by simp [hc, unitInterval.le_one']))
  have hxy' := congrArg Subtype.val hxy
  obtain c | _ := x <;> obtain e | _ := y
  · obtain rfl | ⟨hc, he⟩ := (inl_eq_inl_iff h hp.injective h₀ c e).1 hxy'
    exacts [rfl, (hF c hc).trans (hF e he).symm]
  · exact hF c ((inl_eq_apex_iff h h₀ c).1 hxy')
  · exact (hF e ((inl_eq_apex_iff h h₀ e).1 hxy'.symm)).symm
  · rfl

end Cone

/-! ### The CW structure -/

section CWComplex

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The disjoint union of `X` and a point `y₀` as a CW complex `Y`. Its cells are the point and the
cells of `X`. -/
private lemma exists_cwComplex_disjoint_point :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (univ : Set Y))
      (p : C(X, Y)) (y₀ : Y), IsClosedEmbedding p ∧ y₀ ∉ range p ∧ (∀ y, y = y₀ ∨ y ∈ range p) ∧
        y₀ ∈ skeletonLT (univ : Set Y) 1 ∧
        (∀ n (c : cell (univ : Set Y) n), openCell n c = {y₀} ∨
          ∃ c' : cell (univ : Set X) n, openCell n c = p '' openCell n c') ∧
        ∀ n (c : cell (univ : Set X) n), p '' openCell n c ⊆ skeletonLT (univ : Set Y) (n + 1) := by
  let D : CWComplex.Subcomplex (univ : Set X) := ⊥
  let P := TopPair.ofSubset (X := TopCat.of X) (D : Set X)
  have hD : (D : Set X) = ∅ := Subcomplex.coe_bot
  have hP : range P.map = ∅ := TopPair.range_ofSubset_map.trans hD
  have : IsEmpty P.snd := range_eq_empty_iff.1 hP
  have hc (n) (c : cell (univ : Set X) n) : c ∈ (D.I n)ᶜ := fun h ↦ by
    obtain ⟨x, hx⟩ := openCell_nonempty (C := (univ : Set X)) n c
    exact (hD.subset ((D.mem_I_iff_of_mem_openCell hx).1 h)).elim
  refine ⟨P.ordinaryPairQuotient, inferInstance, D.instT2SpaceOrdinaryPairQuotient,
    D.instCWComplexOrdinaryPairQuotient, P.ordinaryPairQuotientπ.hom,
    P.ordinaryPairQuotientBasepoint, ?_, ?_, fun y ↦ ?_,
    D.instFactBasepointMemSkeletonLTOneOrdinaryPairQuotient.out, fun n c ↦ ?_, fun n c ↦ ?_⟩
  · exact TopCat.isClosedEmbedding_of_isPushout P.isPushout_ordinaryPairQuotient
      (.of_isEmpty _)
  · rintro ⟨x, hx⟩
    exact (hP.subset ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).1 hx)).elim
  · exact (P.exists_ordinaryPairQuotientπ_or_eq_basepoint y).symm
  · obtain ⟨c | c, rfl⟩ := (D.ordinaryPairQuotientCellEquiv n).symm.surjective c
    · refine .inl (((openCell_nonempty n _).subset_singleton_iff).1 ?_)
      rintro _ ⟨x, -, rfl⟩
      exact D.map_ordinaryPairQuotientCellEquiv_symm_inl c x
    · exact .inr ⟨c, D.openCell_ordinaryPairQuotientCellEquiv_symm_inr c⟩
  · exact (D.openCell_ordinaryPairQuotientCellEquiv_symm_inr ⟨c, hc n c⟩).superset.trans
      (openCell_subset_skeletonLT n _)

omit [T2Space X] in
variable {X} in
/-- A closed set is a subcomplex if it contains every open cell that it meets. -/
private lemma exists_subcomplex_eq {Z : Set X} (hZ : IsClosed Z)
    (h : ∀ n (c : cell (univ : Set X) n), openCell n c ⊆ Z ∨ Disjoint (openCell n c) Z) :
    ∃ S : CWComplex.Subcomplex (univ : Set X), (S : Set X) = Z :=
  ⟨Subcomplex.ofIsClosed hZ (empty_subset _) (subset_univ _) fun n c hc ↦
    (h n c).resolve_right (not_disjoint_iff_nonempty_inter.2 hc), Subcomplex.coe_ofIsClosed ..⟩

variable {X}

/-- The attaching map of the cylinder on a subcomplex is cellular. -/
private lemma attach_mem_skeletonLT (A : CWComplex.Subcomplex (univ : Set X)) {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] {p : C(X, Y)} {y₀ : Y}
    (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1)
    (hp : ∀ n (c : cell (univ : Set X) n), p '' openCell n c ⊆ skeletonLT (univ : Set Y) (n + 1))
    (n : ℕ) :
    letI := relCWComplexCylinder (A : Set X) ∅
    ∀ (c : cell ((A : Set X) ×ˢ (univ : Set I)) n) (x : ends (A : Set X)),
      (x : X × I) ∈ cellFrontier n c → attach (A : Set X) p y₀ x ∈
        (skeletonLT (univ : Set Y) n : Set Y) := by
  let := relCWComplexCylinder (A : Set X) ∅
  intro c x hx
  obtain _ | n := n
  · exact isEmptyElim c
  obtain h₁ | h₁ := (mem_ends.1 x.property).2
  · rw [attach_of_eq_zero h₁]
    have hx' : x.val.1 ∈ closedCell n (cellCylinderEquiv n c) := by
      rw [cellFrontier_relCWComplexCylinder] at hx
      exact hx.elim (fun h ↦ cellFrontier_subset_closedCell _ _ h.1) And.left
    obtain ⟨m, hm, c', hc'⟩ :=
      CWComplex.mem_skeletonLT_iff.1 (closedCell_subset_skeletonLT n _ hx')
    exact skeletonLT_mono (Order.add_one_le_of_lt hm)
      (hp m c'.val (mem_image_of_mem p hc'))
  · rw [attach_of_eq_one h₁]
    exact skeletonLT_mono (by exact_mod_cast Nat.le_add_left 1 n) hy₀

/-- Let `Y` be the disjoint union of `X` and the point `y₀`. An open cell of the space `P` obtained
from `Y` by attaching the cylinder is the image of `y₀`, or that of an open cell of `X`, or it
consists of points of the open cylinder. -/
private lemma openCell_cases (A : CWComplex.Subcomplex (univ : Set X)) {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)] {p : C(X, Y)} {y₀ : Y}
    {P : TopCat.{u}} {i : TopCat.of ((A : Set X) ×ˢ univ : Set (X × I)) ⟶ P} {j : TopCat.of Y ⟶ P}
    (h : IsConeSquare (A : Set X) p y₀ i j)
    (hY : ∀ n (c : cell (univ : Set Y) n), openCell n c = {y₀} ∨
      ∃ c' : cell (univ : Set X) n, openCell n c = p '' openCell n c') :
    letI := relCWComplexCylinder (A : Set X) ∅
    ∀ (hg : ∀ n (c : cell ((A : Set X) ×ˢ (univ : Set I)) n) (x : ends (A : Set X)),
      (x : X × I) ∈ cellFrontier n c → attach (A : Set X) p y₀ x ∈
        (skeletonLT (univ : Set Y) n : Set Y)),
    letI := IsPushout.cwComplexOfMapsToSkeletonLT h hg
    ∀ n (c : cell (univ : Set P) n), openCell n c = {j y₀} ∨
      (∃ c' : cell (univ : Set X) n, openCell n c = j ∘ p '' openCell n c') ∨
        openCell n c ⊆ range i ∧ Disjoint (openCell n c) (range j) := by
  let := relCWComplexCylinder (A : Set X) ∅
  intro hg
  let := IsPushout.cwComplexOfMapsToSkeletonLT h hg
  intro n c
  obtain ⟨c | c, rfl⟩ := (h.cwComplexOfMapsToSkeletonLTCellEquiv hg n).symm.surjective c
  · have hj : openCell n ((h.cwComplexOfMapsToSkeletonLTCellEquiv hg n).symm (.inl c)) =
        j '' openCell n c := by
      rw [openCell, openCell, image_image]
      exact image_congr fun x _ ↦ h.cwComplexOfMapsToSkeletonLT_map_inl hg n c x
    rw [hj]
    obtain hc | ⟨c', hc⟩ := hY n c
    · exact .inl (by rw [hc, image_singleton])
    · exact .inr (.inl ⟨c', by rw [hc, image_comp]⟩)
  · have hx {w} (hw : w ∈ openCell n
        ((h.cwComplexOfMapsToSkeletonLTCellEquiv hg n).symm (.inr c))) :
        ∃ e : ((A : Set X) ×ˢ (univ : Set I) : Set (X × I)),
          e.val ∉ ends (A : Set X) ∧ i e = w := by
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨_, disjoint_left.1 (disjointBase n c) (mem_image_of_mem _ hx),
        (h.cwComplexOfMapsToSkeletonLT_map_inr hg n c ⟨x, Metric.ball_subset_closedBall hx⟩).symm⟩
    refine .inr <| .inr ⟨fun w hw ↦ (hx hw).imp fun _ ↦ And.right, disjoint_left.2 ?_⟩
    rintro w hw ⟨y, rfl⟩
    obtain ⟨e, he, hey⟩ := hx hw
    exact he ((inl_eq_inr_iff h e y).1 hey).1

/-- **Attaching a cone along a subcomplex.** For a subcomplex `A` of a Hausdorff CW complex `X`
there is a Hausdorff CW complex `W`, constructed as `X ∪ CA`, which is the union of a subcomplex
`S`, the image of a closed embedding `f` of `X`, and a contractible subcomplex `K` with
`f ⁻¹(K) = A`. -/
theorem exists_cwComplex_union_contractible (A : CWComplex.Subcomplex (univ : Set X)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (S K : CWComplex.Subcomplex (univ : Set W)) (f : C(X, W)),
      IsClosedEmbedding f ∧ range f = S ∧ (S ∪ K : Set W) = univ ∧ f ⁻¹' K = A ∧
        ContractibleSpace K := by
  obtain ⟨Y, _, _, _, p, y₀, hp, h₀, hY, hy₀, hcell, hsk⟩ := exists_cwComplex_disjoint_point X
  let := relCWComplexCylinder (A : Set X) ∅
  obtain ⟨P, i, j, h⟩ : ∃ (P : TopCat.{u}) (i : TopCat.of ((A : Set X) ×ˢ (univ : Set I)) ⟶ P)
      (j : TopCat.of Y ⟶ P), IsPushout (relCWBaseInclusion ((A : Set X) ×ˢ (univ : Set I)))
        (TopCat.ofHom (attach (A : Set X) p y₀)) i j := ⟨_, _, _, .of_hasPushout _ _⟩
  have hg := attach_mem_skeletonLT A hy₀ hsk
  let := h.cwComplexOfMapsToSkeletonLT hg
  have := h.t2Space
  have hj : IsClosedEmbedding j := h.isClosedEmbedding_inr
  have hc := openCell_cases A h hcell hg
  obtain ⟨S, hS⟩ := exists_subcomplex_eq (hj.comp hp).isClosed_range fun n c ↦ by
    obtain hc | ⟨c', hc⟩ | ⟨-, hc⟩ := hc n c
    · rw [hc, disjoint_singleton_left]
      exact .inr fun ⟨x, hx⟩ ↦ h₀ ⟨x, hj.injective hx⟩
    · exact .inl (hc ▸ image_subset_range _ _)
    · exact .inr (hc.mono_right (range_comp_subset_range _ _))
  obtain ⟨K, hK⟩ := exists_subcomplex_eq (Z := insert (j y₀) (range i))
    ((isClosedMap_inl h A.closed hp h₀).isClosed_range.insert _) fun n c ↦ by
    obtain hc | ⟨c', hc⟩ | ⟨hc, -⟩ := hc n c
    · exact .inl (hc ▸ singleton_subset_iff.2 (mem_insert _ _))
    · rw [hc]
      by_cases hA : c' ∈ A.I n
      · exact .inl (image_subset_iff.2 fun x hx ↦
          (inr_mem_cone_iff h hp.injective h₀ x).2 (A.openCell_subset_of_mem hA hx))
      · refine .inr (disjoint_left.2 ?_)
        rintro _ ⟨x, hx, rfl⟩ hx'
        exact disjoint_left.1 (A.disjoint_openCell_subcomplex_of_notMem hA) hx
          ((inr_mem_cone_iff h hp.injective h₀ x).1 hx')
    · exact .inl (hc.trans (subset_insert _ _))
  refine ⟨P, inferInstance, inferInstance, h.cwComplexOfMapsToSkeletonLT hg, S, K, j.hom.comp p,
    hj.comp hp, hS.symm, ?_, ?_, ?_⟩
  · rw [hS, hK]
    refine eq_univ_of_forall fun w ↦ ?_
    obtain ⟨e, rfl⟩ | ⟨y, rfl⟩ := (TopCat.range_union_range_of_isPushout h).superset (mem_univ w)
    · exact .inr (.inr ⟨e, rfl⟩)
    · obtain rfl | ⟨x, rfl⟩ := hY y
      exacts [.inr (.inl rfl), .inl ⟨x, rfl⟩]
  · ext x
    rw [hK]
    exact inr_mem_cone_iff h hp.injective h₀ x
  · have := contractibleSpace_cone h A.closed hp h₀
    exact (Homeomorph.setCongr hK).toHomotopyEquiv.contractibleSpace

end CWComplex

end TauCeti
