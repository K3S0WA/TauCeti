/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.HomologyTheory
public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Unreduced.MayerVietoris

/-!
# The Mayer–Vietoris sequence of two subcomplexes in homology

The homological form of the exact sequence of
`TauCeti.UnreducedCohomologyTheory.exact_mayerVietoris`. Let `X` be a Hausdorff CW complex which is
the union of two subcomplexes `A` and `B`, in this order, and let `E` be an unreduced homology
theory with values in an abelian category. The sequence
`Eₙ₊₁(A) ⊞ Eₙ₊₁(B) ⟶ Eₙ₊₁(X) ⟶ Eₙ(A ∩ B) ⟶ Eₙ(A) ⊞ Eₙ(B) ⟶ Eₙ(X)` is exact
(`TauCeti.UnreducedHomologyTheory.exact_mayerVietoris`).

The map to `Eₙ(X)` is `(a, b) ↦ a + b` and the map out of `Eₙ(A ∩ B)` is `c ↦ (c, -c)`. The
connecting map is `Eₙ₊₁(X) ⟶ Eₙ₊₁(X, B) ≅ Eₙ₊₁(A, A ∩ B) ⟶ Eₙ(A ∩ B)`, with no sign
(`TauCeti.UnreducedHomologyTheory.mayerVietorisδ`). Exchanging `A` and `B` changes its sign. The
proofs pass to the cohomology theory with values in the opposite category.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  Chapter 14, Section 5, pp. 112–113. There the signs are on the other map: `c ↦ (c, c)` and
  `(a, b) ↦ a - b`.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, Chapter I, Section 15.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti.UnreducedHomologyTheory

open CWPair

variable {C : Type*} [Category* C] [Abelian C] (E : UnreducedHomologyTheory.{u} C)
  {X : TopCat.{u}} [T2Space X] [CWComplex (univ : Set X)]
  (A B : CWComplex.Subcomplex (univ : Set X))

/-- The map `(inclusion, inclusion) : Eₙ(A) ⊞ Eₙ(B) ⟶ Eₙ(X)`, that is `(a, b) ↦ a + b`. -/
abbrev mayerVietorisSum (n : ℤ) :
    (E.E n).obj (subcomplex A) ⊞ (E.E n).obj (subcomplex B) ⟶ (E.E n).obj (absolute X) :=
  biprod.desc ((E.E n).map (subcomplexι A)) ((E.E n).map (subcomplexι B))

/-- The map `Eₙ(A ∩ B) ⟶ Eₙ(A) ⊞ Eₙ(B)` with components the inclusion and minus the inclusion,
that is `c ↦ (c, -c)`. -/
abbrev mayerVietorisDiff (n : ℤ) :
    (E.E n).obj (subcomplex (A ⊓ B)) ⟶ (E.E n).obj (subcomplex A) ⊞ (E.E n).obj (subcomplex B) :=
  biprod.lift ((E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := A) inter_subset_left))
    (-(E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := B) inter_subset_right))

variable (h : (A : Set X) ∪ B = univ)

/-- The **Mayer–Vietoris connecting map** `Eₙ₊₁(X) ⟶ Eₙ(A ∩ B)` of a CW complex `X = A ∪ B`: the map
to `Eₙ₊₁(X, B)`, the inverse of the excision isomorphism `Eₙ₊₁(A, A ∩ B) ≅ Eₙ₊₁(X, B)`, and the
connecting map `Eₙ₊₁(A, A ∩ B) ⟶ Eₙ(A ∩ B)`. It depends on the order of `A` and `B`. -/
def mayerVietorisδ (n : ℤ) : (E.E (n + 1)).obj (absolute X) ⟶ (E.E n).obj (subcomplex (A ⊓ B)) :=
  haveI := E.isIso_map_excision (n + 1) X A B h
  (E.E (n + 1)).map (ambientπ.app (ofSubcomplex X B)) ≫
    inv ((E.E (n + 1)).map (excision A B)) ≫
      (E.δ n).app (ofLE (A := A ⊓ B) (B := A) inter_subset_left)

/-- The connecting map as a composite, for any instance of the excision isomorphism. -/
lemma mayerVietorisδ_eq (n : ℤ) [IsIso ((E.E (n + 1)).map (excision A B))] :
    E.mayerVietorisδ A B h n =
      (E.E (n + 1)).map (ambientπ.app (ofSubcomplex X B)) ≫
        inv ((E.E (n + 1)).map (excision A B)) ≫
          (E.δ n).app (ofLE (A := A ⊓ B) (B := A) inter_subset_left) := (rfl)

/-- The Mayer–Vietoris connecting map in homology is that of the opposite cohomology theory. -/
theorem op_mayerVietorisδ (n : ℤ) :
    UnreducedCohomologyTheory.mayerVietorisδ E.op A B h n = (E.mayerVietorisδ A B h n).op := by
  have := E.isIso_map_excision (n + 1) X A B h
  have := E.op.isIso_map_excision (n + 1) X A B h
  have h' : inv ((E.E (n + 1)).map (excision A B)).op =
      (inv ((E.E (n + 1)).map (excision A B))).op :=
    (op_inv _).symm
  exact (E.op.mayerVietorisδ_eq A B h n).trans <|
    (congrArg (fun k ↦ ((E.δ n).app _).op ≫ k ≫
      ((E.E (n + 1)).map (ambientπ.app (ofSubcomplex X B))).op) h').trans
        (Category.assoc _ _ _).symm

private lemma exact_of_op {P Q R : C} {f : P ⟶ Q} {g : Q ⟶ R}
    (h : (ComposableArrows.mk₂ g.op f.op).Exact) : (ComposableArrows.mk₂ f g).Exact :=
  (h.exact 0).unop.exact_toComposableArrows

private lemma exact_of_op_biprod {P Q S Y P' Q' Y' : C} {p' : P' ⟶ Y'} {q' : Q' ⟶ Y'} {d : Y' ⟶ S}
    {i : S ⟶ P} {j : S ⟶ Q} {p : P ⟶ Y} {q : Q ⟶ Y}
    (H : (ComposableArrows.mk₄ (biprod.lift p.op q.op) (biprod.desc i.op (-j.op)) d.op
      (biprod.lift p'.op q'.op)).Exact) :
    (ComposableArrows.mk₄ (biprod.desc p' q') d (biprod.lift i (-j)) (biprod.desc p q)).Exact := by
  have hs {A B Z : C} (a : A ⟶ Z) (b : B ⟶ Z) :
      (biprod.desc a b).op ≫ (biprod.opIso A B).hom = biprod.lift a.op b.op := by
    ext <;> simp [← op_comp]
  have hd : (biprod.opIso P Q).hom ≫ biprod.desc i.op (-j.op) = (biprod.lift i (-j)).op := by
    rw [← Iso.eq_inv_comp]
    ext <;> simp [← op_comp]
  have h₀ : (ComposableArrows.mk₂ (biprod.lift p.op q.op) (biprod.desc i.op (-j.op))).Exact :=
    (H.exact 0).exact_toComposableArrows
  have h₁ : (ComposableArrows.mk₂ (biprod.desc i.op (-j.op)) d.op).Exact :=
    (H.exact 1).exact_toComposableArrows
  have h₂ : (ComposableArrows.mk₂ d.op (biprod.lift p'.op q'.op)).Exact :=
    (H.exact 2).exact_toComposableArrows
  refine ComposableArrows.exact_of_δ₀ (exact_of_op (f := biprod.desc p' q') (g := d) ?_)
    (ComposableArrows.exact_of_δ₀ (exact_of_op (f := d) (g := biprod.lift i (-j)) ?_)
      (exact_of_op (f := biprod.lift i (-j)) (g := biprod.desc p q) ?_))
  · refine ComposableArrows.exact_of_iso (Iso.symm ?_) h₂
    exact ComposableArrows.isoMk₂ (Iso.refl _) (Iso.refl _) (biprod.opIso _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((hs p' q').trans (Category.id_comp _).symm)
  · refine ComposableArrows.exact_of_iso (Iso.symm ?_) h₁
    exact ComposableArrows.isoMk₂ (biprod.opIso _ _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans hd.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine ComposableArrows.exact_of_iso (Iso.symm ?_) h₀
    exact ComposableArrows.isoMk₂ (Iso.refl _) (biprod.opIso _ _) (Iso.refl _)
      ((hs p q).trans (Category.id_comp _).symm) ((Category.comp_id _).trans hd.symm)

/-- **The Mayer–Vietoris sequence.** For a Hausdorff CW complex `X = A ∪ B`, the sequence
`Eₙ₊₁(A) ⊞ Eₙ₊₁(B) → Eₙ₊₁(X) → Eₙ(A ∩ B) → Eₙ(A) ⊞ Eₙ(B) → Eₙ(X)`, with maps `(a, b) ↦ a + b` and
`c ↦ (c, -c)`, is exact at its three middle terms, for every integer `n`. -/
theorem exact_mayerVietoris (n : ℤ) :
    (ComposableArrows.mk₄ (E.mayerVietorisSum A B (n + 1)) (E.mayerVietorisδ A B h n)
      (E.mayerVietorisDiff A B n) (E.mayerVietorisSum A B n)).Exact := by
  have H := E.op.exact_mayerVietoris A B h n
  rw [op_mayerVietorisδ] at H
  exact exact_of_op_biprod H

/-- **The swap rule.** Exchanging the two subcomplexes changes the sign of the Mayer–Vietoris
connecting map. The last map identifies `Eₙ(A ∩ B)` with `Eₙ(B ∩ A)`. -/
theorem mayerVietorisδ_swap (h' : (B : Set X) ∪ A = univ) (n : ℤ) :
    E.mayerVietorisδ A B h n ≫
        (E.E n).map (subcomplexOfLE (A := A ⊓ B) (B := B ⊓ A) (inter_comm (A : Set X) B).subset) =
      -E.mayerVietorisδ B A h' n := by
  have H := E.op.mayerVietorisδ_swap A B h h' n
  rw [op_mayerVietorisδ, op_mayerVietorisδ] at H
  exact Quiver.Hom.op_inj H

/-- **Naturality of the Mayer–Vietoris connecting map** for a continuous map `f : X → Y` carrying
`A` into `A'` and `B` into `B'`. -/
@[reassoc]
theorem mayerVietorisδ_naturality {Y : TopCat.{u}} [T2Space Y] [CWComplex (univ : Set Y)]
    (A' B' : CWComplex.Subcomplex (univ : Set Y)) (h' : (A' : Set Y) ∪ B' = univ) (f : X ⟶ Y)
    (hA : MapsTo f (A : Set X) A') (hB : MapsTo f (B : Set X) B') (n : ℤ) :
    (E.E (n + 1)).map (absoluteMap f) ≫ E.mayerVietorisδ A' B' h' n =
      E.mayerVietorisδ A B h n ≫
        (E.E n).map (subcomplexMap f (A := A ⊓ B) (A' := A' ⊓ B') (hA.inter_inter hB)) := by
  have H := E.op.mayerVietorisδ_naturality A B h A' B' h' f hA hB n
  rw [op_mayerVietorisδ, op_mayerVietorisδ] at H
  exact Quiver.Hom.op_inj H

/-- A morphism of theories commutes with the Mayer–Vietoris connecting maps. -/
@[reassoc]
theorem Hom.mayerVietorisδ_comm {E F : UnreducedHomologyTheory.{u} C} (φ : E ⟶ F) (n : ℤ) :
    E.mayerVietorisδ A B h n ≫ (φ.hom n).app (subcomplex (A ⊓ B)) =
      (φ.hom (n + 1)).app (absolute X) ≫ F.mayerVietorisδ A B h n := by
  have H := UnreducedCohomologyTheory.Hom.mayerVietorisδ_comm A B h ((opFunctor C).map φ.op) n
  have H' : UnreducedCohomologyTheory.mayerVietorisδ F.op A B h n ≫
      ((φ.hom (n + 1)).app (absolute X)).op =
        ((φ.hom n).app (subcomplex (A ⊓ B))).op ≫
          UnreducedCohomologyTheory.mayerVietorisδ E.op A B h n := H
  rw [op_mayerVietorisδ, op_mayerVietorisδ] at H'
  exact (Quiver.Hom.op_inj H').symm

end TauCeti.UnreducedHomologyTheory
