/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Monoidal.Center.Encircle
public import TauCeti.CategoryTheory.Monoidal.Center.Semisimple

/-!
# Averaging morphisms over the simple objects

Let `C` be a fusion category over an algebraically closed field `k`, and let `Z` and `W` be objects
of its Drinfeld centre. A morphism `f : Z.1 ⟶ W.1` of `C` need not commute with the half-braidings.
Its *average* `CategoryTheory.Center.averageHom k Z W f : Z ⟶ W` is the composite of the unit
`Z ⟶ I Z.1` of `forget ⊣ induction`, the induced morphism `I f`, and the counit `I W.1 ⟶ W` of
`induction ⊣ forget`. It is `k`-linear in `f`, natural in `Z` and `W`, and multiplication by the
global dimension on the morphisms that commute with the half-braidings already. For the category of
representations of a finite group this pattern is the average over the group.

If `C` is pivotal, the average has the graphical description

`∑ S, rightDim S • encircle Z (f ▷ S ≫ W.β S)`,

summed over the simple classes: a loop coloured by `S` passes `Z` on one side of `f` and `W` on the
other. That this sum commutes with the half-braidings says that any strand can be moved across
the loop coloured by all simple objects, weighted by their dimensions; this is the handle slide.

## Main declarations

* `CategoryTheory.Center.averageHom`: the average of a morphism of `C` between objects of the
  centre;
* `CategoryTheory.Center.averageHom_map_comp`, `CategoryTheory.Center.averageHom_comp_map`: its
  naturality;
* `CategoryTheory.Center.averageHom_map`: the average of a morphism of the centre is the global
  dimension times this morphism;
* `CategoryTheory.Center.averageHom_f`: the formula with loops in a pivotal category.

## References

* M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra **180** (2003), 159–219,
  [arXiv:math/0111205](https://arxiv.org/abs/math/0111205), Lemma 3.10, where the average in a
  spherical category is defined by the formula with loops, divided by the global dimension
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

universe w v u

namespace CategoryTheory.Center

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

section Average

variable [Fintype (SimpleClasses C)]

/-- The *average* `Z ⟶ W` of a morphism `f : Z.1 ⟶ W.1` between the underlying objects of two
objects of the Drinfeld centre of a fusion category: the unit of
`CategoryTheory.Center.forgetInductionAdjunction`, followed by the induced morphism of `f` and the
counit of `CategoryTheory.Center.inductionForgetAdjunction`. It is not normalized. -/
def averageHom (Z W : Center C) : ((forget C).obj Z ⟶ (forget C).obj W) →ₗ[k] (Z ⟶ W) :=
  Linear.rightComp k Z ((inductionForgetAdjunction k C).counit.app W) ∘ₗ
    ((forgetInductionAdjunction k C).homLinearEquiv k Z ((forget C).obj W)).toLinearMap

variable {Z W : Center C}

/-- The average of `f` is the unit, followed by the induced morphism of `f` and the counit. -/
theorem averageHom_apply (f : (forget C).obj Z ⟶ (forget C).obj W) :
    averageHom k Z W f =
      (forgetInductionAdjunction k C).unit.app Z ≫ (induction k C).map f ≫
        (inductionForgetAdjunction k C).counit.app W := by
  rw [averageHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Adjunction.homLinearEquiv_apply, Linear.rightComp_apply, Adjunction.homEquiv_unit,
    Category.assoc]

/-- The average is natural in the source: precomposing with a morphism of the centre before or
after averaging gives the same morphism. -/
theorem averageHom_map_comp {Z' : Center C} (g : Z' ⟶ Z)
    (f : (forget C).obj Z ⟶ (forget C).obj W) :
    averageHom k Z' W ((forget C).map g ≫ f) = g ≫ averageHom k Z W f := by
  simp only [averageHom_apply, Functor.map_comp, Category.assoc]
  exact ((forgetInductionAdjunction k C).unit.naturality_assoc g _).symm

/-- The average is natural in the target: postcomposing with a morphism of the centre before or
after averaging gives the same morphism. -/
theorem averageHom_comp_map {W' : Center C} (f : (forget C).obj Z ⟶ (forget C).obj W)
    (g : W ⟶ W') :
    averageHom k Z W' (f ≫ (forget C).map g) = averageHom k Z W f ≫ g := by
  simp only [averageHom_apply, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) ((inductionForgetAdjunction k C).counit.naturality g)

/-- The average of a morphism of the centre is the global dimension `TauCeti.normGlobalDim C a`
times this morphism, for any isomorphisms `a S : S ≅ Sᘁᘁ`. -/
theorem averageHom_map (a : ∀ S : SimpleClasses C, S.repr ≅ ((S.repr)ᘁ : C)ᘁ) (g : Z ⟶ W) :
    averageHom k Z W ((forget C).map g) =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (normGlobalDim C a)) • g := by
  rw [← Category.comp_id ((forget C).map g), averageHom_map_comp, averageHom_apply,
    Functor.map_id]
  refine (congrArg (g ≫ _ ≫ ·) (Category.id_comp _)).trans ?_
  rw [forgetInductionAdjunction_unit_app_comp_inductionForgetAdjunction_counit_app k a W,
    Linear.comp_smul, Category.comp_id]

end Average

section Pivotal

variable [PivotalCategory C] {Z W : Center C}

/-- The summand of `S` in the average, computed with the pivotal pairing of `Sᘁ` and `S`. -/
private theorem unit_comp_counit_summand (f : Z.1 ⟶ W.1) (S : C) [Simple S] :
    ((ρ_ Z.1).inv ≫ Z.1 ◁ η_ S Sᘁ ≫ (α_ Z.1 S Sᘁ).inv ≫ (Z.2.β S).hom ▷ Sᘁ ≫
        (α_ S Z.1 Sᘁ).hom) ≫ S ◁ f ▷ Sᘁ ≫ S ◁ (W.2.β Sᘁ).hom ≫ (α_ _ _ _).inv ≫
          @ExactPairing.evaluation C _ _ Sᘁ S (normalizedExactPairing k S) ▷ W.1 ≫
            (λ_ W.1).hom =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim S)) •
        encircle Z (f ▷ Sᘁ ≫ (W.2.β Sᘁ).hom) := by
  rw [normalizedExactPairing_evaluation_eq_smul,
    encircle_eq_of_exactPairing Z (pivotalExactPairing S), ← ExactPairing.pivotalSwap_exact,
    ExactPairing.pivotalSwap_pivotalSwap]
  simp [MonoidalLinear.smul_whiskerRight]

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- The loop around `f` depends on its colour only up to isomorphism. -/
private theorem encircle_whiskerRight_comp_β_congr (f : Z.1 ⟶ W.1) {S T : C} (e : S ≅ T) :
    encircle Z (f ▷ S ≫ (W.2.β S).hom) = encircle Z (f ▷ T ≫ (W.2.β T).hom) := by
  have h := encircle_comp_whiskerRight Z e.hom (f ▷ T ≫ (W.2.β T).hom ≫ e.inv ▷ W.1)
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id] at h
  rw [h, whisker_exchange_assoc, W.2.naturality_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.comp_id]

variable [Fintype (SimpleClasses C)]

/-- **The average in a pivotal fusion category** is the sum over the simple classes `S` of
`rightDim S` times the loop coloured by `S` that passes `Z` on one side of `f` and `W` on the
other. -/
theorem averageHom_f (f : (forget C).obj Z ⟶ (forget C).obj W) :
    (averageHom k Z W f).f = ∑ S : SimpleClasses C,
      endAlgEquivOfSimple k (𝟙_ C) (End.of (rightDim S.repr)) •
        encircle Z (f ▷ S.repr ≫ (W.2.β S.repr).hom) := by
  have key {X Y V V' : C} (u : V ⟶ inductionObj X) (f : X ⟶ Y) (c : inductionObj Y ⟶ V') :
      u ≫ inductionMap f ≫ c = ∑ S, (u ≫ biproduct.π (inductionSummand X) S) ≫
        (S.repr ◁ f ▷ S.reprᘁ) ≫ (biproduct.ι (inductionSummand Y) S ≫ c) := by
    rw [show inductionMap f = _ from biproduct.map_eq]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [averageHom_apply]
  refine (key (X := Z.1) (Y := W.1) _ f _).trans ?_
  -- The summand of `S` in the induced object gives the loop coloured by `Sᘁ`.
  refine Eq.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
    (SimpleClasses.dual_involutive.bijective.sum_comp _)
  refine (congrArg₂ (fun u c ↦ u ≫ S.repr ◁ f ▷ S.reprᘁ ≫ c)
    (forgetInductionAdjunction_unit_app_f_comp_π k C Z S)
    (ι_inductionForgetAdjunction_counit_app_f k W S)).trans
      ((unit_comp_counit_summand k f S.repr).trans ?_)
  rw [rightDim_congr S.dualReprIso, rightDim_rightDual]
  exact congrArg (_ • ·) (encircle_whiskerRight_comp_β_congr f S.dualReprIso).symm

end Pivotal

end CategoryTheory.Center
