/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Quillen
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Brown's lemma and derivability

A functor which sends trivial cofibrations between cofibrant objects into a class of morphisms
with two out of three and identities sends every weak equivalence between cofibrant objects into
that class. Dually, preservation of trivial fibrations between fibrant objects implies preservation
of weak equivalences between fibrant objects. After composition with a localization, these
preservation results say that the functor is derived on cofibrant or fibrant objects respectively.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.2.7.
* M. Hovey, *Model categories*, Lemma 1.1.12.
-/

public section

open CategoryTheory MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra

universe v v' v'' u u' u''

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D]

/-- **K. Brown's lemma**, cofibrant form. Let `C` be a model category and `D` a category.
Let `W` be a class of morphisms on `D` containing identities and satisfying two out of three.
If `F : C ⥤ D` sends every cofibration `f` which is a weak equivalence
between cofibrant objects to a morphism in `W`, then `F` sends every weak equivalence `f` between
cofibrant objects to a morphism in `W`. -/
theorem map_mem_of_weakEquivalence_of_isCofibrant
    (F : C ⥤ D) (W : MorphismProperty D)
    [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W (F.map f))
    ⦃X Y : C⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    W (F.map f) := by
  let h : CofibrantBrownFactorization f := Classical.arbitrary _
  have : Cofibration h.i := ⟨h.hi⟩
  have : IsCofibrant h.Z := isCofibrant_of_cofibration h.i
  have hi : W (F.map h.i) := hF h.i inferInstance inferInstance inferInstance inferInstance
  have hs : W (F.map h.s) := hF h.s inferInstance inferInstance inferInstance inferInstance
  have hsp : W (F.map h.s ≫ F.map h.p) := by
    rw [← F.map_comp, h.s_p, F.map_id]
    exact W.id_mem _
  have hp : W (F.map h.p) := W.of_precomp _ _ hs hsp
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ hi hp

/-- A left Quillen functor sends every weak equivalence between cofibrant objects to a weak
equivalence. This is the restricted form of Brown's lemma applied to its preservation of trivial
cofibrations. -/
lemma IsLeftQuillen.map_weakEquivalence_of_isCofibrant
    (F : C ⥤ D) [ModelCategory D] [IsLeftQuillen F]
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by
  rw [weakEquivalence_iff]
  apply map_mem_of_weakEquivalence_of_isCofibrant F (weakEquivalences D) ?_ f
  intro A B g _ _ hg hWE
  let _ : Cofibration g := hg
  let _ : WeakEquivalence g := hWE
  exact (weakEquivalence_iff _).1 (IsLeftQuillen.map_weakEquivalence_of_cofibration F g)

/-- **K. Brown's lemma**, fibrant form. Let `C` be a model category and `D` a category.
Let `W` be a class of morphisms on `D` containing identities and satisfying two out of three.
If `F : C ⥤ D` sends every fibration `f` which is a weak equivalence
between fibrant objects to a morphism in `W`, then `F` sends every weak equivalence `f` between
fibrant objects to a morphism in `W`.

The proof uses `FibrantBrownFactorization`: from `f = i ≫ p` and `i ≫ r = 1`, the hypothesis
applies to the trivial fibrations `p` and `r`. Cancellation of `F(r)` on the right of
`F(i) ≫ F(r)` gives membership of `F(i)`, and composition with `F(p)` concludes. -/
theorem map_mem_of_weakEquivalence_of_isFibrant
    (F : C ⥤ D) (W : MorphismProperty D)
    [W.HasTwoOutOfThreeProperty] [W.ContainsIdentities]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → W (F.map f))
    ⦃X Y : C⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [WeakEquivalence f] :
    W (F.map f) := by
  let h : FibrantBrownFactorization f := Classical.arbitrary _
  have : Fibration h.p := ⟨h.hp⟩
  have : IsFibrant h.Z := isFibrant_of_fibration h.r
  have hp : W (F.map h.p) := hF h.p inferInstance inferInstance inferInstance inferInstance
  have hr : W (F.map h.r) := hF h.r inferInstance inferInstance inferInstance inferInstance
  have hir : W (F.map h.i ≫ F.map h.r) := by
    rw [← F.map_comp, h.i_r, F.map_id]
    exact W.id_mem _
  have hi : W (F.map h.i) := W.of_postcomp _ _ hr hir
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ hi hp

/-- Let `C` be a model category and `D` and `H` categories. If `W_E` is a class on `D`
containing identities and satisfying two out of three, `F : C ⥤ D` sends every cofibration
which is a weak equivalence between cofibrant objects into `W_E`, and `L_E : D ⥤ H` localizes
`W_E`, then `F ⋙ L_E` inverts all weak equivalences between cofibrant objects. This is
`(CofibrantObject.localizerMorphism C).Derives (F ⋙ L_E)`. -/
theorem CofibrantObject.localizerMorphism_derives_comp
    {H : Type u''} [Category.{v''} H]
    (F : C ⥤ D) (W_E : MorphismProperty D)
    [_hWEtwoOutOfThree : W_E.HasTwoOutOfThreeProperty]
    [_hWEcontainsIdentities : W_E.ContainsIdentities]
    (L_E : D ⥤ H) [L_E.IsLocalization W_E]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → IsCofibrant Y →
      Cofibration f → WeakEquivalence f → W_E (F.map f)) :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L_E) := by
  intro X Y f hf
  rw [← weakEquivalence_iff, weakEquivalence_iff_of_objectProperty] at hf
  -- The localizer's functor is the full-subcategory inclusion, whose map is `f.hom`.
  change IsIso (L_E.map (F.map f.hom))
  exact map_mem_of_weakEquivalence_of_isCofibrant (F ⋙ L_E) (isomorphisms H)
    (fun {_ _} g hX hY hCof hg ↦ Localization.inverts L_E W_E (F.map g)
      (hF g hX hY hCof hg)) f.hom

/-- Let `C` be a model category and `D` and `H` categories. If `W_E` is a class on `D`
containing identities and satisfying two out of three, `F : C ⥤ D` sends every fibration
which is a weak equivalence between fibrant objects into `W_E`, and `L_E : D ⥤ H` localizes `W_E`,
then `F ⋙ L_E` inverts all weak equivalences between fibrant objects. Equivalently, this is
`(FibrantObject.localizerMorphism C).Derives (F ⋙ L_E)`. -/
theorem FibrantObject.localizerMorphism_derives_comp
    {H : Type u''} [Category.{v''} H]
    (F : C ⥤ D) (W_E : MorphismProperty D)
    [_hWEtwoOutOfThree : W_E.HasTwoOutOfThreeProperty]
    [_hWEcontainsIdentities : W_E.ContainsIdentities]
    (L_E : D ⥤ H) [L_E.IsLocalization W_E]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
      Fibration f → WeakEquivalence f → W_E (F.map f)) :
    (FibrantObject.localizerMorphism C).Derives (F ⋙ L_E) := by
  intro X Y f hf
  rw [← weakEquivalence_iff, weakEquivalence_iff_of_objectProperty] at hf
  -- The localizer's functor is the full-subcategory inclusion, whose map is `f.hom`.
  change IsIso (L_E.map (F.map f.hom))
  exact map_mem_of_weakEquivalence_of_isFibrant (F ⋙ L_E) (isomorphisms H)
    (fun {_ _} g hX hY hFib hg ↦ Localization.inverts L_E W_E (F.map g)
      (hF g hX hY hFib hg)) f.hom

/-- The canonical localization at the weak equivalences of a model category inverts a weak
equivalence between cofibrant objects. This example instantiates Brown's lemma with the class of
isomorphisms in the constructed localization; its restricted hypothesis is supplied by the
localization's inversion property. -/
example {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    IsIso ((weakEquivalences C).Q.map f) :=
  map_mem_of_weakEquivalence_of_isCofibrant (weakEquivalences C).Q (isomorphisms _)
    (fun {_ _} g _ _ _ hg ↦ Localization.inverts _ _ g ((weakEquivalence_iff g).1 hg)) f

end HomotopicalAlgebra
