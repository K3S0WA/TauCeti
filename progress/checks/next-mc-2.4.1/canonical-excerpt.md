Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, ModelCategories README §2.4.1 and §1.3.1.

### 2.4 Quillen bifunctors

**2.4.1.** Define: a bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` between model categories is a *left Quillen bifunctor* when
it preserves initial objects in each variable (`F(∅, Y)` and `F(X, ∅)` are initial for all `X`, `Y`) and the
pushout-product (Mathlib `Functor.PushoutObjObj`) of a cofibration of `C₁` with a cofibration of `C₂` is a
cofibration, and a trivial cofibration if one of the two is. Prove: for cofibrant `X` the functor `F(X, −)`
is left Quillen in the sense of preserving cofibrations and trivial cofibrations, and symmetrically; `F`
satisfies the hypothesis of §1.3.1. (Hovey, Def. 4.2.1; HTT, Def. A.3.1.1, whose condition (b), preservation
of small colimits in each variable, implies the condition on initial objects and holds for the left adjoint
of an adjunction of two variables.)

*Proof route.* For `∅ ⟶ X` and `j : K ⟶ L` the source of the pushout-product is the pushout of `F(X, K)`
along the map from the initial object `F(∅, K)` to `F(∅, L)`, which is initial too, so the pushout-product is
`F(X, j)`.

*Needs:* §1.3.1, §2.1.1.

### 1.3 Two variables

**1.3.1.** Prove: let `C₁`, `C₂` be model categories and `F : C₁ ⥤ C₂ ⥤ E` a bifunctor to a category with
weak equivalences as in §1.1.1 such that `F(X, −)` and `F(−, Y)` send trivial cofibrations between cofibrant
objects into `W_E` for cofibrant `X`, `Y`. Then `F` is derived by the product of the cofibrant derivability
structures, and has a left derived bifunctor computed on pairs of cofibrant objects. (Cf. Hovey,
Prop. 4.3.1, for Quillen adjunctions of two variables.)

*Needs:* §1.1.1; Mathlib product derivability structures, `IsLeftDerivedFunctor₂`; Tau Ceti
`LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`.
