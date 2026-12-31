/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The Mayer–Vietoris sequence of a ladder

Given a commutative ladder in an abelian category

```text
X₁ --f--> X₂ --g--> X₃ --h--> X₄
|α        |β        |γ        |δ
Y₁ --f'-> Y₂ --g'-> Y₃ --h'-> Y₄
```

with exact rows, `α` an epimorphism and `δ` a monomorphism, the sequence `X₂ ⟶ Y₂ ⊞ X₃ ⟶ Y₃` with
maps `(β, g)` and `(g', -γ)` is exact (`CategoryTheory.CommSq.exact_shortComplex'_of_epi_of_mono`).
In a ladder of long exact sequences in which every third vertical map is an isomorphism this gives
the middle term of the Mayer–Vietoris sequence, the Barratt–Whitehead lemma. The version for
additive groups and identities in place of `α` and `δ` is `Function.Exact.prod_sub`. The whole
sequence `X ⟶ A ⊞ B ⟶ S ⟶ X' ⟶ A' ⊞ B'` of such a ladder is
`CategoryTheory.Abelian.exact_mk₄_of_ladder`. Its connecting map changes sign when the two subspaces
are exchanged, by the hexagon lemma `CategoryTheory.Abelian.hexagon`.

## References

* M. G. Barratt and J. H. C. Whitehead, *The first nonvanishing group of an `(n+1)`-ad*,
  Proc. London Math. Soc. (3) 6 (1956), 417–439.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, Chapter I, Section 15 (the exact sequence of a triad and its signs).
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- **The Mayer–Vietoris sequence of a ladder at its middle term.** Given a commutative diagram

```text
X₁ --f--> X₂ --g--> X₃ --h--> X₄
|α        |β        |γ        |δ
Y₁ --f'-> Y₂ --g'-> Y₃ --h'-> Y₄
```

whose top row is exact at `X₃` and composes to zero at `X₂`, whose bottom row is exact at `Y₂` and
composes to zero at `Y₃`, with `α` an epimorphism and `δ` a monomorphism, the sequence
`X₂ ⟶ Y₂ ⊞ X₃ ⟶ Y₃` with maps `(β, g)` and `(g', -γ)` is exact. -/
theorem CommSq.exact_shortComplex'_of_epi_of_mono {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} {f : X₁ ⟶ X₂}
    {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₄} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃} {h' : Y₃ ⟶ Y₄} {α : X₁ ⟶ Y₁}
    {β : X₂ ⟶ Y₂} {γ : X₃ ⟶ Y₃} {δ : X₄ ⟶ Y₄} [Epi α] [Mono δ] (hfg : f ≫ g = 0) {hgh : g ≫ h = 0}
    (hX : (ShortComplex.mk g h hgh).Exact) {hfg' : f' ≫ g' = 0}
    (hY : (ShortComplex.mk f' g' hfg').Exact) (hgh' : g' ≫ h' = 0) (hαβ : f ≫ β = α ≫ f')
    (sq : CommSq β g g' γ) (hγδ : h ≫ δ = γ ≫ h') : sq.shortComplex'.Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A z hz ↦ ?_
  obtain ⟨y, x, rfl⟩ : ∃ y x, z = biprod.lift y x :=
    ⟨z ≫ biprod.fst, z ≫ biprod.snd, biprod.hom_ext _ _ (by simp) (by simp)⟩
  have hyx : y ≫ g' = x ≫ γ := by simpa [← sub_eq_add_neg, sub_eq_zero] using hz
  -- `x` lifts to `X₂`, and the lift is corrected by the image of `X₁`.
  obtain ⟨A₁, π₁, _, x₂, hx₂⟩ := hX.exact_up_to_refinements x <| by
    rw [← cancel_mono δ, Category.assoc, hγδ, ← reassoc_of% hyx, hgh', comp_zero, zero_comp]
  dsimp at hx₂
  obtain ⟨A₂, π₂, _, y₁, hy₁⟩ := hY.exact_up_to_refinements (π₁ ≫ y - x₂ ≫ β) <| by
    simp [hyx, sq.w, reassoc_of% hx₂]
  obtain ⟨A₃, π₃, _, x₁, hx₁⟩ := surjective_up_to_refinements_of_epi α y₁
  dsimp at hy₁
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, epi_comp _ _, π₃ ≫ π₂ ≫ x₂ + x₁ ≫ f, ?_⟩
  apply biprod.hom_ext
  · have : π₃ ≫ π₂ ≫ (π₁ ≫ y - x₂ ≫ β) = x₁ ≫ f ≫ β := by
      rw [hy₁, reassoc_of% hx₁, hαβ]
    simpa [sub_eq_iff_eq_add'] using this
  · simp [hx₂, hfg]

/-- **The Barratt–Whitehead sequence of a ladder.** Given a commutative diagram

```text
R --j--> X --k--> B --d--> R' --j'--> X' --k'--> B'
|x       |a       |b       |x'        |a'
P --i--> A --l--> S --e--> P' --i'--> A'
```

with exact rows in which `x` is an epimorphism and `x'` an isomorphism, the sequence
`X ⟶ A ⊞ B ⟶ S ⟶ X' ⟶ A' ⊞ B'` with maps `(a, k)`, `(l, -b)`, `e ≫ x'⁻¹ ≫ j'` and `(a', k')` is
exact at its three middle terms. -/
theorem Abelian.exact_mk₄_of_ladder {R X B R' X' B' P A S P' A' : C}
    {j : R ⟶ X} {k : X ⟶ B} {d : B ⟶ R'} {j' : R' ⟶ X'} {k' : X' ⟶ B'}
    {i : P ⟶ A} {l : A ⟶ S} {e : S ⟶ P'} {i' : P' ⟶ A'}
    {x : R ⟶ P} {a : X ⟶ A} {b : B ⟶ S} {x' : R' ⟶ P'} {a' : X' ⟶ A'} [Epi x] [IsIso x']
    (hj : (ComposableArrows.mk₂ j k).Exact) (hk : (ComposableArrows.mk₂ k d).Exact)
    (hd : (ComposableArrows.mk₂ d j').Exact) (hj' : (ComposableArrows.mk₂ j' k').Exact)
    (hi : (ComposableArrows.mk₂ i l).Exact) (hl : (ComposableArrows.mk₂ l e).Exact)
    (he : (ComposableArrows.mk₂ e i').Exact)
    (s₁ : x ≫ i = j ≫ a) (s₂ : a ≫ l = k ≫ b) (s₃ : b ≫ e = d ≫ x') (s₄ : x' ≫ i' = j' ≫ a') :
    (ComposableArrows.mk₄ (biprod.lift a k) (biprod.desc l (-b)) (e ≫ inv x' ≫ j')
      (biprod.lift a' k')).Exact := by
  have jk : j ≫ k = 0 := hj.toIsComplex.zero 0
  have dj : d ≫ j' = 0 := hd.toIsComplex.zero 0
  have jk' : j' ≫ k' = 0 := hj'.toIsComplex.zero 0
  have le : l ≫ e = 0 := hl.toIsComplex.zero 0
  have ei : e ≫ i' = 0 := he.toIsComplex.zero 0
  have t₃ : b ≫ e ≫ inv x' = d := by rw [reassoc_of% s₃, IsIso.hom_inv_id, Category.comp_id]
  have t₄ : inv x' ≫ j' ≫ a' = i' := by rw [← s₄, IsIso.inv_hom_id_assoc]
  refine ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
    (show biprod.lift a k ≫ biprod.desc l (-b) = 0 by simp [s₂])
    (CommSq.exact_shortComplex'_of_epi_of_mono jk (hk.exact 0) (hi.exact 0) le s₁.symm ⟨s₂⟩
      s₃.symm))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (show biprod.desc l (-b) ≫ e ≫ inv x' ≫ j' = 0 from
        biprod.hom_ext' _ _ (by simp [reassoc_of% le]) (by simp [reassoc_of% t₃, dj]))
      ((ShortComplex.exact_iff_exact_up_to_refinements _).2 fun W (c : W ⟶ S) hc ↦ ?_))
      (ComposableArrows.exact₂_mk _
        (show (e ≫ inv x' ≫ j') ≫ biprod.lift a' k' = 0 from
          biprod.hom_ext _ _ (by simp [t₄, ei]) (by simp [jk']))
        ((ShortComplex.exact_iff_exact_up_to_refinements _).2 fun W (y : W ⟶ X') hy ↦ ?_)))
  · replace hc : (c ≫ e ≫ inv x') ≫ j' = 0 := by simpa using hc
    obtain ⟨W₁, π₁, _, (b₀ : W₁ ⟶ B), hb⟩ := (hd.exact 0).exact_up_to_refinements _ hc
    replace hb : π₁ ≫ c ≫ e ≫ inv x' = b₀ ≫ d := hb
    obtain ⟨W₂, π₂, _, (a₀ : W₂ ⟶ A), ha⟩ := (hl.exact 0).exact_up_to_refinements (π₁ ≫ c - b₀ ≫ b)
      (show (π₁ ≫ c - b₀ ≫ b) ≫ e = 0 by simp [s₃, ← reassoc_of% hb])
    replace ha : π₂ ≫ (π₁ ≫ c - b₀ ≫ b) = a₀ ≫ l := ha
    refine ⟨W₂, π₂ ≫ π₁, inferInstance, biprod.lift a₀ (-(π₂ ≫ b₀)),
      show _ = biprod.lift a₀ _ ≫ biprod.desc l (-b) from ?_⟩
    simp [← ha]
  · replace hy : y ≫ biprod.lift a' k' = 0 := hy
    have hya : y ≫ a' = 0 := by simpa using hy =≫ biprod.fst
    obtain ⟨W₁, π₁, _, (w : W₁ ⟶ R'), hw⟩ := (hj'.exact 0).exact_up_to_refinements y
      (show y ≫ k' = 0 by simpa using hy =≫ biprod.snd)
    replace hw : π₁ ≫ y = w ≫ j' := hw
    obtain ⟨W₂, π₂, _, (c : W₂ ⟶ S), hc⟩ := (he.exact 0).exact_up_to_refinements (w ≫ x')
      (show (w ≫ x') ≫ i' = 0 by rw [Category.assoc, s₄, ← reassoc_of% hw, hya, comp_zero])
    replace hc : π₂ ≫ w ≫ x' = c ≫ e := hc
    refine ⟨W₂, π₂ ≫ π₁, inferInstance, c, show _ = c ≫ e ≫ inv x' ≫ j' from ?_⟩
    rw [← reassoc_of% hc, IsIso.hom_inv_id_assoc, Category.assoc, hw]

/-- **The hexagon lemma.** The two ways around the hexagon from `S` to `X` through `Q` add up to
zero: `Q` is the biproduct of `P₁` and `P₂` by `p₁`, `p₂` and the inclusions `i₂`, `i₁`. -/
theorem Abelian.hexagon {S X Q P₁ P₂ R₁ R₂ : C}
    {D : S ⟶ Q} {J : Q ⟶ X} {p₁ : Q ⟶ P₁} {p₂ : Q ⟶ P₂} {i₁ : R₁ ⟶ Q} {i₂ : R₂ ⟶ Q}
    {e₁ : R₂ ⟶ P₁} {e₂ : R₁ ⟶ P₂} [IsIso e₁] [IsIso e₂] {d₁ : S ⟶ P₁} {d₂ : S ⟶ P₂}
    {j₁ : R₁ ⟶ X} {j₂ : R₂ ⟶ X} (h : i₂ ≫ p₂ = 0) (he : (ComposableArrows.mk₂ i₁ p₁).Exact)
    (hD : D ≫ J = 0) (he₁ : i₂ ≫ p₁ = e₁) (he₂ : i₁ ≫ p₂ = e₂) (hd₁ : D ≫ p₁ = d₁)
    (hd₂ : D ≫ p₂ = d₂) (hj₁ : i₁ ≫ J = j₁) (hj₂ : i₂ ≫ J = j₂) :
    d₁ ≫ inv e₁ ≫ j₂ = -(d₂ ≫ inv e₂ ≫ j₁) := by
  subst he₁ he₂ hd₁ hd₂ hj₁ hj₂
  have h₁ : i₁ ≫ p₁ = 0 := he.toIsComplex.zero 0
  let w : Q ⟶ Q := 𝟙 Q - p₁ ≫ inv (i₂ ≫ p₁) ≫ i₂ - p₂ ≫ inv (i₁ ≫ p₂) ≫ i₁
  have w₁ : w ≫ p₁ = 0 := by simp [w, h₁]
  have w₂ : w ≫ p₂ = 0 := by simp [w, h]
  obtain ⟨W, π, _, (v : W ⟶ R₁), hv⟩ := (he.exact 0).exact_up_to_refinements w w₁
  replace hv : π ≫ w = v ≫ i₁ := hv
  have hv₀ : v = 0 := (cancel_mono (i₁ ≫ p₂)).1 (by rw [← reassoc_of% hv, w₂]; simp)
  have hw : w = 0 := (cancel_epi π).1 (by rw [hv, hv₀, zero_comp, comp_zero])
  have := D ≫= hw =≫ J
  simp only [w, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, hD, Category.assoc,
    zero_comp, comp_zero, zero_sub] at this
  simp only [Category.assoc]
  rw [← sub_eq_zero, sub_neg_eq_add, ← neg_eq_zero, neg_add, ← sub_eq_add_neg, this]

end CategoryTheory
