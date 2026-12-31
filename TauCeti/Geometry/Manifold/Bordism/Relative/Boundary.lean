/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Bordism.Relative.Trans
public import TauCeti.Geometry.Manifold.Bordism.Trans
import TauCeti.Geometry.Manifold.Bordism.Relative.End
import TauCeti.Geometry.Manifold.Bordism.Relative.Sublevel
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Extend
import TauCeti.Geometry.Manifold.Gluing.Boundary.RegularValue
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.SmoothEmbedding.CodimensionZero
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Relative bordism, closed manifolds and boundaries

The three geometric facts behind the exact bordism sequence of a pair `(X, A)`. Here `A` is any
subset of `X`.

* `TauCeti.RelBordism.exists_bordant_map`: a closed manifold over `X` that is a relative boundary is
  bordant to a closed manifold over `A`, namely the free face.
* `TauCeti.RelBordism.bordant_boundary_empty`: if a relative cycle is a relative boundary, then its
  boundary is null-bordant over `A`. The null-bordism is the free face, enlarged by a collar.
* `TauCeti.RelBordismCycle.exists_relBordant_ofBordismCycle`: a relative cycle whose boundary is
  null-bordant over `A` is relatively bordant to a closed manifold, obtained by gluing the
  null-bordism to it.

## Implementation notes

The free face of a relative bordism `W` is a closed subset of the closed manifold `∂W`, whose
boundary is that of the cycle. Instead of an atlas on this subset we use a slightly larger one,
which contains a collar of the cycle up to depth `1 / 8` and is a regular sublevel in `∂W`. Pushing
the collar back maps it to `A`.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964), Chapter I,
  §5, pp. 11–13, for the oriented version.
-/

open CategoryTheory.Limits Function Manifold Set Topology TopologicalSpace
open scoped ContDiff

universe u v

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {X : Type v} [TopologicalSpace X] {A : Set X}

/-- **An enlarged complement.** Let the compact manifold `M` with boundary lie with codimension zero
in the closed manifold `B`. The complement of its interior, enlarged by a collar of `∂M` in `M`, is
the sublevel `{f ≤ 0}` of a smooth function on `B` with regular value `0`. Its boundary `{f = 0}` is
the image of an embedding `κ` of `∂M`, and a map `S`, which is constant outside `M`, sends the
collar back to `∂M`. -/
private theorem RelBordismCycle.exists_enlarged_complement (s : RelBordismCycle.{u} (n + 1) X A)
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) B]
    [IsManifold (𝓡 (n + 1)) ∞ B] [T2Space B] {j : s.M → B}
    (hj : IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ j) :
    ∃ (f : B → ℝ) (S : C(B, B)) (κ : ↥((𝓡∂ (n + 1)).boundary s.M) → B),
      ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f ∧ IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) f 0 ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ κ ∧ (∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) κ z)) ∧
      Injective κ ∧ (∀ p, f p = 0 ↔ p ∈ range κ) ∧ (∀ z, S (κ z) = j z) ∧
      (∀ p, f p ≤ 0 → p ∈ range j → ∃ z : ↥((𝓡∂ (n + 1)).boundary s.M), S p = j z) ∧
      ∀ p ∉ range j, S p = p := by
  have := isManifold_boundary (n := n) (k := ∞) s.M
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary s.M) := s.boundary.compactSpace
  have hji := hj.isEmbedding.injective
  obtain ⟨C⟩ := nonempty_smoothCollar (n := n) (M := s.M)
  obtain ⟨α, hαs, -, hα1, hα, hαC, hαq⟩ := C.exists_contMDiff_isRegularValue_one
  replace hαq := hαq 1 ⟨le_rfl, one_lt_two⟩
  obtain ⟨R, -, hRb, hR1⟩ := C.isCollar.exists_homotopy_push
  have hR1' (z) (q : normalIioOpens 1) (hq : (q : EuclideanHalfSpace 1).val 0 ≤ 1 / 4) :
      R (1, C (z, q)) = z := by
    simpa using hR1 z (homeomorphNormalIioOpens 1 q) (by simpa using hq)
  let q : normalIioOpens 1 := (homeomorphNormalIioOpens 1).symm ⟨1 / 8, by norm_num⟩
  have hq : (q : EuclideanHalfSpace 1).val 0 = 1 / 8 := val_zero_homeomorphNormalIioOpens_symm _
  have hαj (x) : extend j α 0 (j x) = α x := hji.extend_apply _ _ x
  let S : unitInterval × B → B := extend (Prod.map id j) (j ∘ R) Prod.snd
  have hS : Continuous S := hj.continuous_extend_snd (by simp) rfl R fun u x hx ↦ hRb u ⟨x, hx⟩
  have hSj (x) : S (1, j x) = j (R (1, x)) :=
    (injective_id.prodMap hji).extend_apply (j ∘ R) Prod.snd (1, x)
  have hκ := C.contMDiff_comp_slice q (J := 𝓡 (n + 1)) (j := j) fun z ↦
    hj.isLocalDiffeomorphAt_of_isInteriorPoint (by simp) rfl
      ((C.apply_mem_interior_iff (z, q)).2 (by rw [hq]; norm_num))
  refine ⟨fun p ↦ extend j α 0 p - 1, ⟨fun p ↦ S (1, p), by fun_prop⟩, fun z ↦ j (C (z, q)),
    (hj.contMDiff_extend_zero (by simp) rfl hαs hα).sub contMDiff_const, ?_, hκ.1, hκ.2,
    fun z z' h ↦ congrArg Prod.fst (C.injective (hji h)), fun p ↦ ⟨fun hp ↦ ?_, ?_⟩,
    fun z ↦ (hSj _).trans (congrArg j (hR1' z q (by rw [hq]; norm_num))), ?_, fun p h ↦ ?_⟩
  · refine isRegularValue_iff.2 fun p hp ↦ ?_
    exact (isRegularPoint_sub_const (𝕜 := ℝ) 1 _).comp <| (hj.isRegularValue_extend_zero (by simp)
      rfl hα one_ne_zero hα1).isRegularPoint (sub_eq_zero.1 hp)
  · replace hp : extend j α 0 p = 1 := sub_eq_zero.1 hp
    have hpj : p ∈ range j := by
      by_contra h
      exact zero_ne_one ((extend_apply' _ _ _ h).symm.trans hp)
    obtain ⟨x, rfl⟩ := hpj
    rw [hαj] at hp
    obtain ⟨⟨z, q'⟩, rfl, hd⟩ := (hαq x).1 hp
    have hqq : q' = q := (homeomorphNormalIioOpens 1).injective
      (Subtype.ext (by simpa using hd.trans hq.symm))
    exact ⟨z, hqq ▸ rfl⟩
  · rintro ⟨z, rfl⟩
    exact sub_eq_zero.2 ((hαj _).trans ((hαq _).2 ⟨(z, q), rfl, hq⟩))
  · rintro _ hp ⟨x, rfl⟩
    obtain ⟨p, rfl, hp'⟩ := hαC x ((hαj x).symm.trans_le (sub_nonpos.1 hp))
    exact ⟨p.1, (hSj _).trans (congrArg j (hR1' _ _ hp'))⟩
  · exact extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ h ⟨y.2, congrArg Prod.snd hy⟩

namespace RelBordism

/-- A closed end of a relative bordism is a union of components of the boundary. -/
private theorem isLocalDiffeomorph_incl_inl {s : BordismCycle.{u} n X}
    {t : RelBordismCycle.{u} n X A} (b : RelBordism (.ofBordismCycle A s) t) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      ((b.incl ∘ Sum.inl) ∘ (RelBordismCycle.ofBordismCycleDiffeomorph A s).symm) := fun x ↦
  have := isManifold_boundary (n := n) (k := ∞) b.W
  ((RelBordismCycle.ofBordismCycleDiffeomorph A s).symm.isLocalDiffeomorph x).comp
    (hg := b.isSmoothEmbedding_incl_inl.isLocalDiffeomorphAt_of_isInteriorPoint (by simp) rfl
      BoundarylessManifold.isInteriorPoint)

private theorem F_mem_of_notMem_range {s : RelBordismCycle.{u} n X A}
    (b : RelBordism s (.empty n A)) (z : ↥((𝓡∂ (n + 1)).boundary b.W))
    (hz : z ∉ range (b.incl ∘ Sum.inl)) : b.F z ∈ A :=
  b.F_mem z fun ⟨x, hx⟩ ↦ x.rec (fun x hx ↦ hz ⟨x, hx⟩) (fun x ↦ isEmptyElim x) hx

private theorem injective_incl_inl {s : BordismCycle.{u} n X}
    {t : RelBordismCycle.{u} n X A} (b : RelBordism (.ofBordismCycle A s) t) :
    Injective ((b.incl ∘ Sum.inl) ∘ (RelBordismCycle.ofBordismCycleDiffeomorph A s).symm) :=
  b.isSmoothEmbedding_incl_inl.isEmbedding.injective.comp (EquivLike.injective _)

public section

/-- A closed manifold over `X` that is a relative boundary for the pair `(X, A)` is bordant to a
closed manifold over `A`, namely to the rest of the boundary. -/
theorem exists_bordant_map {s : BordismCycle.{u} n X}
    (b : RelBordism (.ofBordismCycle A s) (.empty n A)) :
    ∃ t : BordismCycle.{u} n A, Bordant s (t.map (.subtypeVal _)) := by
  have := isManifold_boundary (n := n) (k := ∞) b.W
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary b.W) := isCompact_iff_compactSpace.1
    ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional b.W).isCompact
  let Φ := RelBordismCycle.ofBordismCycleDiffeomorph A s
  let j : s.M → ↥((𝓡∂ (n + 1)).boundary b.W) := (b.incl ∘ Sum.inl) ∘ Φ.symm
  have hj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ j := b.isLocalDiffeomorph_incl_inl
  -- the rest of the boundary
  let V : Opens ↥((𝓡∂ (n + 1)).boundary b.W) :=
    ⟨(range j)ᶜ, (isCompact_range hj.contMDiff.continuous).isClosed.isOpen_compl⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 hj.isOpen_range.isClosed_compl.isCompact
  have hr : range j = range (b.incl ∘ Sum.inl) := EquivLike.range_comp _ _
  let t : BordismCycle.{u} n A :=
    { M := V
      f := fun z ↦ ⟨b.F z.val, b.F_mem_of_notMem_range z.val (hr ▸ z.property)⟩
      hf := (b.F.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ }
  have hφ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Sum.elim j (Subtype.val : V → _)) :=
    hj.sumElim isLocalDiffeomorph_subtype_val
  have hφb : Bijective (Sum.elim j (Subtype.val : V → _)) := by
    refine ⟨b.injective_incl_inl.sumElim Subtype.val_injective fun x z h ↦ z.property ⟨x, h⟩,
      fun z ↦ ?_⟩
    by_cases hz : z ∈ range j
    · exact hz.elim fun x hx ↦ ⟨.inl x, hx⟩
    · exact ⟨.inr ⟨z, hz⟩, rfl⟩
  have hφc := hφ.coe_diffeomorphOfBijective hφb
  refine ⟨t, Bordism.bordant
    { W := b.W
      F := b.F
      boundaryDiffeomorph := hφ.diffeomorphOfBijective hφb
      F_inl := fun x ↦ (congrArg (fun z ↦ b.F z.val) (congrFun hφc (.inl x))).trans ?_
      F_inr := fun z ↦ congrArg (fun z ↦ b.F z.val) (congrFun hφc (.inr z)) }⟩
  exact (b.F_inl _).trans ((RelBordismCycle.ofBordismCycle_f_apply A s _).trans
    (congrArg s.f (Φ.apply_symm_apply x)))

/-- A relative bordism for the pair `(X, ∅)` from a closed manifold to the empty one gives a
null-bordism. -/
theorem bordant_empty {s : BordismCycle.{u} n X}
    (b : RelBordism (.ofBordismCycle ∅ s) (.empty n ∅)) : Bordant s (.empty n X) := by
  obtain ⟨t, ht⟩ := b.exists_bordant_map
  have : IsEmpty (t.map (.subtypeVal _)).M := ⟨fun x ↦ (t.f x).property⟩
  exact ht.trans (Bordism.ofDiffeomorph (s := t.map (.subtypeVal _))
    ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩ isEmptyElim).bordant

/-- **The boundary of a relative boundary.** If a relative cycle for `(X, A)` is a relative
boundary, its boundary is null-bordant over `A`. -/
theorem bordant_boundary_empty {s : RelBordismCycle.{u} (n + 1) X A}
    (b : RelBordism s (.empty (n + 1) A)) : Bordant s.boundary (.empty n A) := by
  have := isManifold_boundary (n := n + 1) (k := ∞) b.W
  have := isManifold_boundary (n := n) (k := ∞) s.M
  have : CompactSpace ↥((𝓡∂ (n + 1 + 1)).boundary b.W) := isCompact_iff_compactSpace.1
    ((𝓡∂ (n + 1 + 1)).isClosed_boundary_of_finiteDimensional b.W).isCompact
  obtain ⟨f, S, κ, hf, hreg, hκ, hκ', hκi, hfκ, hSκ, hSj, hS⟩ :=
    s.exists_enlarged_complement b.isSmoothEmbedding_incl_inl
  have hSA (p) (hp : f p ≤ 0) : b.F (S p) ∈ A := by
    by_cases h : p ∈ range (b.incl ∘ Sum.inl)
    · obtain ⟨z, hz⟩ := hSj p hp h
      rw [hz]
      exact mem_of_eq_of_mem (b.F_inl _) (s.mapsTo_boundary z.property)
    · rw [hS p h]
      exact b.F_mem_of_notMem_range p h
  let F : C({p | f p ≤ 0}, A) := ⟨fun p ↦ ⟨b.F (S p), hSA _ p.property⟩, by fun_prop⟩
  let Φ := RelBordismCycle.ofBordismCycleDiffeomorph (∅ : Set A) s.boundary
  have hι := isSmoothEmbedding_comp_diffeomorph
    (.sumEmpty (borderedModel n) (M' := (RelBordismCycle.empty n (∅ : Set A)).M) _ ∞)
    (RelBordismCycle.isSmoothEmbedding_ofBordismCycleDiffeomorph (∅ : Set A) s.boundary)
  suffices Nonempty (RelBordism (.ofBordismCycle (∅ : Set A) s.boundary) (.empty n ∅)) from
    this.elim (·.bordant_empty)
  refine nonempty_of_sublevel (by simp) hf hreg
    (isClosed_le hf.continuous continuous_const).isCompact hι hκ hκ'
    (hκi.comp hι.isEmbedding.injective) (fun _ ↦ .of_forall fun z ↦ (hfκ _).2 ⟨z, rfl⟩) F ?_ ?_
  · rintro (x | x) _
    · refine Subtype.ext ((congrArg (fun p ↦ b.F p.val) (hSκ _)).trans ((b.F_inl _).trans ?_))
      exact (congrArg Subtype.val (RelBordismCycle.ofBordismCycle_f_apply _ s.boundary x)).symm
    · exact isEmptyElim x
  · intro p hp h
    obtain ⟨z, rfl⟩ := (hfκ p).1 hp
    exact (h ⟨.inl (Φ.symm z), congrArg κ (Φ.apply_symm_apply z)⟩).elim

/-- Let the relative cycle `s` be smoothly embedded in the closed manifold `q`, over `X`, such that
the rest of `q` goes to `A`. Then a relative bordism from `q` is also one from `s`. -/
noncomputable def restrictLeft {s t : RelBordismCycle.{u} n X A} {q : BordismCycle.{u} n X}
    (b : RelBordism (.ofBordismCycle A q) t) {i : s.M → q.M}
    (hi : IsSmoothEmbedding (borderedModel n) (𝓡 n) ∞ i) (hf : ∀ x, q.f (i x) = s.f x)
    (hA : ∀ z ∉ range i, q.f z ∈ A) : RelBordism s t where
  W := b.W
  F := b.F
  incl := b.incl ∘ Sum.map ((RelBordismCycle.ofBordismCycleDiffeomorph A q).symm ∘ i) id
  isSmoothEmbedding_incl := by
    have := isManifold_boundary (n := n) (k := ∞) b.W
    have hc := b.isSmoothEmbedding_incl.isEmbedding
    refine ⟨isImmersion_iff_forall_isImmersionAt.2 ?_, hc.comp ?_⟩
    · rintro (x | y)
      · refine (isImmersionAt_comp_isLocalDiffeomorphAt_iff (isLocalDiffeomorph_sumInl x)).1 ?_
        have h : IsImmersionAt (borderedModel n) (𝓡 n) ∞ (((b.incl ∘ Sum.inl) ∘
            (RelBordismCycle.ofBordismCycleDiffeomorph A q).symm) ∘ i) x :=
          isImmersionAt_isLocalDiffeomorphAt_comp (b.isLocalDiffeomorph_incl_inl (i x))
            (hi.isImmersion.isImmersionAt x)
        exact h
      · refine (isImmersionAt_comp_isLocalDiffeomorphAt_iff (isLocalDiffeomorph_sumInr y)).1 ?_
        exact b.isSmoothEmbedding_incl_inr.isImmersion.isImmersionAt y
    · let Φ := RelBordismCycle.ofBordismCycleDiffeomorph A q
      exact ((Φ.symm.continuous.comp hi.isEmbedding.continuous).sumMap
        continuous_id).isClosedEmbedding
          ((Φ.symm.injective.comp hi.isEmbedding.injective).sumMap injective_id) |>.isEmbedding
  F_inl x := (b.F_inl _).trans <| (RelBordismCycle.ofBordismCycle_f_apply A q _).trans <|
    (congrArg q.f (Diffeomorph.apply_symm_apply _ _)).trans (hf x)
  F_inr := b.F_inr
  F_mem z hz := by
    by_cases h : z ∈ range b.incl
    · obtain ⟨x | y, rfl⟩ := h
      · refine mem_of_eq_of_mem ((b.F_inl x).trans (RelBordismCycle.ofBordismCycle_f_apply A q x))
          (hA _ fun ⟨w, hw⟩ ↦ hz ⟨.inl w, ?_⟩)
        exact congrArg (b.incl ∘ .inl) ((congrArg _ hw).trans (Diffeomorph.symm_apply_apply _ x))
      · exact (hz ⟨.inr y, rfl⟩).elim
    · exact b.F_mem z h

end

end RelBordism

public section

/-- A relative cycle for `(X, A)` whose boundary is null-bordant over `A` is relatively bordant to a
closed manifold over `X`. The closed manifold is obtained by gluing the null-bordism to the relative
cycle along the boundary. -/
theorem RelBordismCycle.exists_relBordant_ofBordismCycle (s : RelBordismCycle.{u} (n + 1) X A)
    (h : Bordant s.boundary (.empty n A)) :
    ∃ q : BordismCycle.{u} (n + 1) X, RelBordant s (.ofBordismCycle A q) := by
  obtain ⟨b⟩ := bordant_iff.1 h
  let e : ↥((𝓡∂ (n + 1)).boundary s.M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary b.W) :=
    (Diffeomorph.sumEmpty (𝓡 n) s.boundary.M ∞).symm.trans b.boundaryDiffeomorph
  obtain ⟨c⟩ := nonempty_smoothCollar (n := n) (M := s.M)
  obtain ⟨d⟩ := nonempty_smoothCollar (n := n) (M := b.W)
  let := BoundaryPushout.chartedSpace c d e
  have := BoundaryPushout.isManifold c d e
  let G := BoundaryPushout.desc e.toHomeomorph s.f (.comp (.subtypeVal A) b.F) fun x ↦
    (congrArg Subtype.val (b.F_inl x)).symm
  let q : BordismCycle.{u} (n + 1) X :=
    { M := BoundaryPushout e.toHomeomorph
      f := G
      hf := G.continuous }
  refine ⟨q, ?_⟩
  obtain ⟨b'⟩ := relBordant_iff.1 (RelBordant.refl (.ofBordismCycle A q))
  refine (b'.restrictLeft (BoundaryPushout.isSmoothEmbedding_inl c d e (by simp))
    (BoundaryPushout.desc_inl _ _ _ _)
    fun z hz ↦ ?_).relBordant
  obtain ⟨w, rfl⟩ := ((BoundaryPushout.range_inl_union_range_inr e.toHomeomorph).ge
    (mem_univ z)).resolve_left hz
  exact mem_of_eq_of_mem (BoundaryPushout.desc_inr _ _ _ _ w) (b.F w).property

end

end TauCeti
