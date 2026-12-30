/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.RepresentedBy
public import TauCeti.CategoryTheory.HalfExact.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.Logic.Equiv.Nat
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Brown representability for half-exact functors

Let `C` be a category with coproducts and weak pushouts, and `G` a family of objects of `C` that
detects isomorphisms: a morphism `f : X ⟶ Y` is an isomorphism as soon as composition with `f` is a
bijection `(G i ⟶ X) → (G i ⟶ Y)` for every `i`. Suppose that every sequence `X₀ ⟶ X₁ ⟶ ⋯` has a
weak colimit such that every morphism from a `G i` to it factors through a stage. Then every
half-exact contravariant functor `F` to types which takes coproducts to products, and whose values
on the `G i` are small, is representable: there are an object `X` and an element `u` of `F(X)` such
that `f ↦ F(f)(u)` is a bijection `(Y ⟶ X) → F(Y)` for every `Y`.

This is a variant of the categorical form of Brown's theorem, from his *Abstract homotopy theory*.
It is meant for the homotopy category of connected pointed CW complexes, with the spheres of
positive dimension as `G`. No zero object, group structure or triangulation is used, so this is not
a case of Brown representability for triangulated categories,
`CategoryTheory.Functor.exists_bijective_of_isHomological`.

## The proof

Call `(X, u)` *universal on `G`* if `f ↦ F(f)(u)` is a bijection `(G i ⟶ X) → F(G i)` for every
`i`. Every `(Y, v)` maps to a pair which is universal on `G`: starting from the coproduct of `Y` and
copies of the `G i`, one for each element of `F(G i)`, identify at each step all pairs of morphisms
from a `G i` along which the element has the same pullback, by a weak coequalizer, and pass to the
weak colimit of the sequence. A morphism between pairs universal on `G` is an isomorphism. Apply
the construction to `(Y ⨿ X, (v, u))` to see that `v` is a pullback of `u`, and to a weak
coequalizer of `f, g : Y ⟶ X` with `F(f)(u) = F(g)(u)` to see that `f = g`.

## Main results

* `CategoryTheory.Functor.IsHalfExact.exists_isRepresentedBy`: the representability theorem.
* `CategoryTheory.Functor.IsHalfExact.isRepresentable`: the same with Mathlib's
  `Functor.IsRepresentable`.
* `CategoryTheory.Functor.IsHalfExact.exists_map_ι_eq`: a half-exact functor is surjective onto the
  compatible families of a weak sequential colimit.

## References

* E. H. Brown, *Abstract homotopy theory*, Trans. Amer. Math. Soc. 119 (1965), 79–85.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, for the proof in
  the case of CW complexes.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TauCeti

namespace CategoryTheory.Functor

/-- Every family of parallel pairs `f j, g j : A j ⟶ B` has a joint weak coequalizer `q`, and an
element over `B` equalized by all pairs comes from it, for a half-exact functor taking coproducts
to products. It is the weak pushout of the morphism from two copies of the `A j` to `B` along the
codiagonal of `∐ A`. -/
private lemma IsHalfExact.exists_weakCoequalizer {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ Type w}
    (hF : F.IsHalfExact) [HasWeakPullbacks Cᵒᵖ] {J : Type*} [HasCoproductsOfShape J C]
    [HasCoproductsOfShape (J × Bool) C] [PreservesLimitsOfShape (Discrete (J × Bool)) F]
    [PreservesLimitsOfShape (Discrete J) F] {A : J → C} {B : C} (f g : ∀ j, A j ⟶ B) :
    ∃ (Q : C) (q : B ⟶ Q), (∀ j, f j ≫ q = g j ≫ q) ∧
      (∀ ⦃Z : C⦄ (h : B ⟶ Z), (∀ j, f j ≫ h = g j ≫ h) → ∃ d : Q ⟶ Z, q ≫ d = h) ∧
      ∀ b : F.obj (op B), (∀ j, F.map (f j).op b = F.map (g j).op b) →
        ∃ x : F.obj (op Q), F.map q.op x = b := by
  let A' : J × Bool → C := fun p ↦ A p.1
  let k : ∐ A' ⟶ B := Sigma.desc fun p ↦ cond p.2 (f p.1) (g p.1)
  let c : ∐ A' ⟶ ∐ A := Sigma.desc fun p ↦ Sigma.ι A p.1
  obtain ⟨Q, q, r, hQ⟩ := exists_isWeakPushout k c
  have hq (p : J × Bool) : cond p.2 (f p.1) (g p.1) ≫ q = Sigma.ι A p.1 ≫ r := by
    simpa [k, c] using Sigma.ι A' p ≫= hQ.w
  refine ⟨Q, q, fun j ↦ (hq (j, true)).trans (hq (j, false)).symm, fun Z h hh ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨d, hd, -⟩ := hQ.exists_desc h (Sigma.desc fun j ↦ f j ≫ h)
      (Sigma.hom_ext _ _ (by simp [A', k, c, hh]))
    exact ⟨d, hd⟩
  · obtain ⟨y, hy⟩ := (F.bijective_map_op_sigma_ι A).2 fun j ↦ F.map (f j).op b
    replace hy (j : J) : F.map (Sigma.ι A j).op y = F.map (f j).op b := congrFun hy j
    obtain ⟨x, hx, -⟩ := hF.exists_map_eq hQ b y ((F.bijective_map_op_sigma_ι A').1 (funext (by
      simp [← map_comp_apply, ← op_comp, A', k, c, hb, hy])))
    exact ⟨x, hx⟩

/-- **A half-exact functor is surjective onto the compatible families of a weak sequential
colimit.** Let `F` be a half-exact contravariant functor to types taking coproducts indexed by
`ℕ` to products. If `c` is a weak colimit of `D : ℕ ⥤ C`, every family of elements of the `F(D n)`
compatible with the restrictions comes from an element of `F(c.pt)`. -/
theorem IsHalfExact.exists_map_ι_eq {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ Type w}
    (hF : F.IsHalfExact) [HasWeakPullbacks Cᵒᵖ] [HasCoproductsOfShape ℕ C]
    [PreservesLimitsOfShape (Discrete ℕ) F] {D : ℕ ⥤ C} (c : Cocone D)
    (hc : ∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n)
    (x : ∀ n, F.obj (op (D.obj n)))
    (hx : ∀ n, F.map (D.map (homOfLE n.le_succ)).op (x (n + 1)) = x n) :
    ∃ y : F.obj (op c.pt), ∀ n, F.map (c.ι.app n).op y = x n := by
  let e : ℕ ≃ ℕ × Bool := Equiv.boolProdNatEquivNat.symm.trans (Equiv.prodComm _ _)
  have : HasCoproductsOfShape (ℕ × Bool) C :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence e)
  have : PreservesLimitsOfShape (Discrete (ℕ × Bool)) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence e) F
  obtain ⟨b, hb⟩ := (F.bijective_map_op_sigma_ι D.obj).2 x
  replace hb (n : ℕ) : F.map (Sigma.ι D.obj n).op b = x n := congrFun hb n
  -- The weak coequalizer of the identity and the shift of `∐ D`.
  obtain ⟨Q, q, hq, -, hF'⟩ := hF.exists_weakCoequalizer (Sigma.ι D.obj)
    fun n ↦ D.map (homOfLE n.le_succ) ≫ Sigma.ι D.obj (n + 1)
  obtain ⟨z, hz⟩ := hF' b fun n ↦ by rw [op_comp, map_comp_apply, hb, hb, hx]
  obtain ⟨d, hd⟩ := hc ⟨Q, NatTrans.ofSequence (fun n ↦ Sigma.ι D.obj n ≫ q)
    fun n ↦ by simpa using (hq n).symm⟩
  refine ⟨F.map d.op z, fun n ↦ ?_⟩
  rw [← map_comp_apply, ← op_comp, hd]
  simp [hz, hb]

section Construction

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] {F : Cᵒᵖ ⥤ Type w}
  [∀ J : Type v, PreservesLimitsOfShape (Discrete J) F] {ι : Type v} (G : ι → C)

/-- Two elements over `X` and `Y` are pullbacks of one element, over a coproduct of `X` and `Y`. -/
private lemma exists_binary {X Y : C} (x : F.obj (op X)) (y : F.obj (op Y)) :
    ∃ (W : C) (a : X ⟶ W) (b : Y ⟶ W) (w : F.obj (op W)), F.map a.op w = x ∧ F.map b.op w = y := by
  let A : ULift.{v} Bool → C := fun j ↦ cond j.down X Y
  obtain ⟨w, hw⟩ := (F.bijective_map_op_sigma_ι A).2 fun
    | ⟨true⟩ => x
    | ⟨false⟩ => y
  exact ⟨∐ A, Sigma.ι A ⟨true⟩, Sigma.ι A ⟨false⟩, w, congrFun hw ⟨true⟩, congrFun hw ⟨false⟩⟩

/-- The first stage of the construction: an element `u` over some `X` which pulls back to `v` and of
which every element over every `G i` is a pullback. -/
private lemma exists_surjective [∀ i, Small.{v} (F.obj (op (G i)))] {Y : C} (v : F.obj (op Y)) :
    ∃ (X : C) (u : F.obj (op X)) (h : Y ⟶ X), F.map h.op u = v ∧
      ∀ i, Function.Surjective fun g : G i ⟶ X ↦ F.map g.op u := by
  let A : (Σ i, Shrink.{v} (F.obj (op (G i)))) → C := fun p ↦ G p.1
  obtain ⟨x, hx⟩ := (F.bijective_map_op_sigma_ι A).2 fun p ↦ (equivShrink _).symm p.2
  obtain ⟨X, h, k, u, hv, hu⟩ := exists_binary v x
  refine ⟨X, u, h, hv, fun i y ↦ ⟨Sigma.ι A ⟨i, equivShrink _ y⟩ ≫ k, ?_⟩⟩
  simpa [hu] using (congrFun hx ⟨i, equivShrink _ y⟩).trans (Equiv.symm_apply_apply _ y)

variable [HasWeakPullbacks Cᵒᵖ]

/-- The inductive step of the construction: a morphism `X ⟶ Y` which identifies all morphisms from
some `G i` along which `u` has the same pullback, and an element over `Y` pulling back to `u`. -/
private lemma IsHalfExact.exists_step (hF : F.IsHalfExact) (X : C) (u : F.obj (op X)) :
    ∃ (Y : C) (j : X ⟶ Y) (v : F.obj (op Y)), F.map j.op v = u ∧
      ∀ i (g g' : G i ⟶ X), F.map g.op u = F.map g'.op u → g ≫ j = g' ≫ j := by
  let J := Σ i, {p : (G i ⟶ X) × (G i ⟶ X) // F.map p.1.op u = F.map p.2.op u}
  obtain ⟨Y, j, hj, -, h⟩ := hF.exists_weakCoequalizer (A := fun p : J ↦ G p.1)
    (fun p ↦ p.2.val.1) (fun p ↦ p.2.val.2)
  obtain ⟨v, hv⟩ := h u fun p ↦ p.2.property
  exact ⟨Y, j, v, hv, fun i g g' hg ↦ hj ⟨i, (g, g'), hg⟩⟩

/-- The iteration of the inductive step: a sequence `X ⟶ X₀ ⟶ X₁ ⟶ ⋯` and compatible elements over
its objects, the first pulling back to `u`, such that each step identifies all morphisms from some
`G i` along which the element has the same pullback. -/
private lemma IsHalfExact.exists_sequence (hF : F.IsHalfExact) {X : C} (u : F.obj (op X)) :
    ∃ (D : ℕ ⥤ C) (x : ∀ n, F.obj (op (D.obj n))) (k : X ⟶ D.obj 0), F.map k.op (x 0) = u ∧
      (∀ n, F.map (D.map (homOfLE n.le_succ)).op (x (n + 1)) = x n) ∧
      ∀ n i (g g' : G i ⟶ D.obj n), F.map g.op (x n) = F.map g'.op (x n) →
        g ≫ D.map (homOfLE n.le_succ) = g' ≫ D.map (homOfLE n.le_succ) := by
  choose Z j w hw hj using hF.exists_step G
  let S : ℕ → Σ X : C, F.obj (op X) := fun n ↦ Nat.rec ⟨X, u⟩ (fun _ p ↦ ⟨Z p.1 p.2, w p.1 p.2⟩) n
  let D : ℕ ⥤ C := Functor.ofSequence fun n ↦ j (S n).1 (S n).2
  have hD (n : ℕ) : D.map (homOfLE n.le_succ) = j (S n).1 (S n).2 :=
    Functor.ofSequence_map_homOfLE_succ _ n
  refine ⟨D, fun n ↦ (S n).2, 𝟙 X, ConcreteCategory.congr_hom (F.map_id (op X)) u,
    fun n ↦ ?_, fun n i g g' h ↦ ?_⟩
  · rw [hD]
    exact hw _ _
  · rw [hD]
    exact hj _ _ i g g' h

/-- Every element `v` over `Y` is the pullback of an element `u` over some `X` for which
`g ↦ F(g)(u)` is a bijection `(G i ⟶ X) → F(G i)` for every `i`. -/
private lemma IsHalfExact.exists_hom_bijective (hF : F.IsHalfExact)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g)
    [∀ i, Small.{v} (F.obj (op (G i)))] {Y : C} (v : F.obj (op Y)) :
    ∃ (X : C) (u : F.obj (op X)) (h : Y ⟶ X), F.map h.op u = v ∧
      ∀ i, Function.Bijective fun g : G i ⟶ X ↦ F.map g.op u := by
  obtain ⟨X₀, u₀, h₀, hv, hu₀⟩ := exists_surjective G v
  obtain ⟨D, x, k, hk, hx, hD⟩ := hF.exists_sequence G u₀
  obtain ⟨c, hc, hG⟩ := hseq D
  have := hasCoproductsOfShape_of_small.{v} C ℕ
  have : PreservesLimitsOfShape (Discrete ℕ) F :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{v}) F
  obtain ⟨u, hu⟩ := hF.exists_map_ι_eq c hc x hx
  have hN (N : ℕ) {A : C} (p : A ⟶ D.obj N) : F.map (p ≫ c.ι.app N).op u = F.map p.op (x N) := by
    rw [op_comp, map_comp_apply, hu]
  refine ⟨c.pt, u, h₀ ≫ k ≫ c.ι.app 0, by simp [hu, hk, hv],
    fun i ↦ ⟨fun g g' hg ↦ ?_, fun y ↦ ?_⟩⟩
  · -- Two morphisms `G i ⟶ X` factor through a common stage, and the next step identifies them.
    obtain ⟨n, p, rfl⟩ := hG i g
    obtain ⟨m, p', rfl⟩ := hG i g'
    obtain ⟨N, hn, hm⟩ : ∃ N, n ≤ N ∧ m ≤ N := ⟨_, le_max_left n m, le_max_right n m⟩
    rw [← c.w (homOfLE hn), ← c.w (homOfLE hm), ← Category.assoc, ← Category.assoc] at hg ⊢
    have h := hD N i _ _ ((hN N _).symm.trans (hg.trans (hN N _)))
    simpa only [Category.assoc, c.w] using h =≫ c.ι.app (N + 1)
  · obtain ⟨g, hg⟩ := hu₀ i y
    exact ⟨g ≫ k ≫ c.ι.app 0, by simp [hu, hk, hg]⟩

end Construction

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [HasWeakPullbacks Cᵒᵖ]
  {F : Cᵒᵖ ⥤ Type w} [∀ J : Type v, PreservesLimitsOfShape (Discrete J) F]
  {ι : Type v} {G : ι → C} [∀ i, Small.{v} (F.obj (op (G i)))]

/-- **Brown representability for half-exact functors.** Let `C` be a category with coproducts and
weak pushouts, `G` a family of objects detecting isomorphisms, and suppose that every sequence in
`C` has a weak colimit such that every morphism from a `G i` to it factors through a stage. Let `F`
be a half-exact contravariant functor to types taking coproducts to products, with small values on
the `G i`. Then `F` has a universal element: there are an object `X` and an element `u` of `F(X)`
such that `f ↦ F(f)(u)` is a bijection `(Y ⟶ X) → F(Y)` for every object `Y`. -/
theorem IsHalfExact.exists_isRepresentedBy (hF : F.IsHalfExact)
    (hG : (ObjectProperty.ofObj G).IsDetecting)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g) :
    ∃ (X : C) (u : F.obj (op X)), F.IsRepresentedBy u := by
  -- A morphism between two pairs which are universal on `G` is an isomorphism.
  have key {X X' : C} {u : F.obj (op X)} {u' : F.obj (op X')} (k : X ⟶ X')
      (hk : F.map k.op u' = u) (hu : ∀ i, Function.Bijective fun g : G i ⟶ X ↦ F.map g.op u)
      (hu' : ∀ i, Function.Bijective fun g : G i ⟶ X' ↦ F.map g.op u') : IsIso k := by
    refine hG k fun _ ⟨i⟩ ↦ (Function.bijective_iff_existsUnique _).1
      ((Function.Bijective.of_comp_iff' (hu' i) _).1 ?_)
    simpa [Function.comp_def, hk] using hu i
  obtain ⟨x₀, -⟩ := (F.bijective_map_op_sigma_ι fun i : PEmpty.{v + 1} ↦ i.elim).2 fun i ↦ i.elim
  obtain ⟨X, u, -, -, hu⟩ := hF.exists_hom_bijective G hseq x₀
  refine ⟨X, u, ⟨fun {Y} ↦ ⟨fun f g hfg ↦ ?_, fun v ↦ ?_⟩⟩⟩
  · obtain ⟨Q, q, hq, -, h⟩ :=
      hF.exists_weakCoequalizer (fun _ : PUnit.{v + 1} ↦ f) (fun _ ↦ g)
    obtain ⟨x, hx⟩ := h u fun _ ↦ hfg
    obtain ⟨X', u', h, hh, hu'⟩ := hF.exists_hom_bijective G hseq x
    have := key (q ≫ h) (by simp [hh, hx]) hu hu'
    exact (cancel_mono (q ≫ h)).1 (by rw [reassoc_of% hq ⟨⟩])
  · obtain ⟨W, a, b, w, hv, hw⟩ := exists_binary v u
    obtain ⟨X', u', h, hh, hu'⟩ := hF.exists_hom_bijective G hseq w
    obtain ⟨l, -, hl⟩ := (key (b ≫ h) (by simp [hh, hw]) hu hu').out
    have hl' : F.map l.op u = u' := by
      simp [← hw, ← hh, ← map_comp_apply, ← op_comp, hl]
    exact ⟨a ≫ h ≫ l, by simp [hl', hh, hv]⟩

/-- **Brown representability for half-exact functors**, with Mathlib's notion of representable
functor. The hypotheses are those of
`CategoryTheory.Functor.IsHalfExact.exists_isRepresentedBy`. -/
theorem IsHalfExact.isRepresentable (hF : F.IsHalfExact)
    (hG : (ObjectProperty.ofObj G).IsDetecting)
    (hseq : ∀ D : ℕ ⥤ C, ∃ c : Cocone D,
      (∀ s : Cocone D, ∃ d : c.pt ⟶ s.pt, ∀ n, c.ι.app n ≫ d = s.ι.app n) ∧
      ∀ i (g : G i ⟶ c.pt), ∃ (n : ℕ) (g' : G i ⟶ D.obj n), g' ≫ c.ι.app n = g) :
    F.IsRepresentable :=
  IsRepresentable.iff_exists_isRepresentedBy.2 (hF.exists_isRepresentedBy hG hseq)

end CategoryTheory.Functor
