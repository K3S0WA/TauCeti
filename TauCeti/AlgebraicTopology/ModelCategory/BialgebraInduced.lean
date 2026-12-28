/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleInduced
public import TauCeti.CategoryTheory.Monad.Bialgebra

/-!
# Induced model structures on bialgebras

For an accessible monad `T` and accessible comonad `P` on an accessible model category, the
categories of `T`-algebras and `P`-coalgebras are locally presentable. Their forgetful functors
therefore satisfy the hypotheses of the accessible induction theorem. A distributive law of `P`
over `T` then gives two induced model structures on bialgebras: the right-induced structure from
`P`-coalgebras and the left-induced structure from `T`-algebras.

The two acyclicity proofs use the free and cofree bialgebra adjunctions. No additional acyclicity
hypothesis on bialgebras is assumed.

## Main definitions

* `HomotopicalAlgebra.ModelCategory.algebraModel` and `coalgebraModel`.
* `HomotopicalAlgebra.ModelCategory.rightInducedBialgebra`.
* `HomotopicalAlgebra.ModelCategory.leftInducedBialgebra`.

## References

* K. Hess, M. Kędziorek, E. Riehl and B. Shipley, *A necessary and sufficient condition for
  induced model structures*, Corollary 2.3.5.
-/

@[expose] public section

namespace HomotopicalAlgebra

open CategoryTheory Limits MorphismProperty CategoryTheory.DistributiveLaw.Bialgebra

universe w v u

variable {M : Type u} [Category.{v} M] [ModelCategory M] [IsAccessibleModel.{w} M]

namespace ModelCategory

local instance : IsLocallyPresentable.{w} M := IsAccessibleModel.isLocallyPresentable

/-- The right-induced model structure on algebras for an accessible monad. -/
@[instance_reducible]
noncomputable def algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) : ModelCategory T.Algebra := by
  let _ : IsLocallyPresentable.{w} T.Algebra := T.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialFibrations M).inverseImage T.forget).llp
      ((trivialFibrations M).inverseImage T.forget) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hI T.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((fibrations M).inverseImage T.forget).llp
      ((fibrations M).inverseImage T.forget) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ T.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.rightInduced T.forget hT

/-- The left-induced model structure on coalgebras for an accessible comonad. -/
@[instance_reducible]
noncomputable def coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) : ModelCategory P.Coalgebra := by
  let _ : IsLocallyPresentable.{w} P.Coalgebra := P.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((cofibrations M).inverseImage P.forget)
      ((cofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialCofibrations M).inverseImage P.forget)
      ((trivialCofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.leftInduced P.forget hP

/-- The induced model structure on monad algebras is accessible. -/
theorem isAccessibleModel_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @IsAccessibleModel.{w} T.Algebra _ (algebraModel T hT) := by
  let _ : IsLocallyPresentable.{w} T.Algebra := T.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialFibrations M).inverseImage T.forget).llp
      ((trivialFibrations M).inverseImage T.forget) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hI T.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((fibrations M).inverseImage T.forget).llp
      ((fibrations M).inverseImage T.forget) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ T.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.isAccessibleModel_rightInduced T.forget hT

/-- The induced model structure on comonad coalgebras is accessible. -/
theorem isAccessibleModel_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @IsAccessibleModel.{w} P.Coalgebra _ (coalgebraModel P hP) := by
  let _ : IsLocallyPresentable.{w} P.Coalgebra := P.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((cofibrations M).inverseImage P.forget)
      ((cofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialCofibrations M).inverseImage P.forget)
      ((trivialCofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.isAccessibleModel_leftInduced P.forget hP

@[simp]
lemma weakEquivalences_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @weakEquivalences _ _ (algebraModel T hT).categoryWithWeakEquivalences =
      (weakEquivalences M).inverseImage T.forget := rfl

@[simp]
lemma cofibrations_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @cofibrations _ _ (algebraModel T hT).categoryWithCofibrations =
      ((trivialFibrations M).inverseImage T.forget).llp := rfl

@[simp]
lemma fibrations_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @fibrations _ _ (algebraModel T hT).categoryWithFibrations =
      (fibrations M).inverseImage T.forget := rfl

@[simp]
lemma weakEquivalences_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @weakEquivalences _ _ (coalgebraModel P hP).categoryWithWeakEquivalences =
      (weakEquivalences M).inverseImage P.forget := rfl

@[simp]
lemma cofibrations_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @cofibrations _ _ (coalgebraModel P hP).categoryWithCofibrations =
      (cofibrations M).inverseImage P.forget := rfl

@[simp]
lemma fibrations_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @fibrations _ _ (coalgebraModel P hP).categoryWithFibrations =
      ((trivialCofibrations M).inverseImage P.forget).rlp := rfl

lemma trivialCofibrations_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @trivialCofibrations _ _ (algebraModel T hT).categoryWithCofibrations
        (algebraModel T hT).categoryWithWeakEquivalences =
      ((fibrations M).inverseImage T.forget).llp := by
  let _ : IsLocallyPresentable.{w} T.Algebra := T.isLocallyPresentable
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((fibrations M).inverseImage T.forget).llp
      ((fibrations M).inverseImage T.forget) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ T.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact rightInduced_trivialCofibrations_eq T.forget hT

lemma trivialFibrations_algebraModel (T : Monad M) [(T : M ⥤ M).IsAccessible.{w}]
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget) :
    @trivialFibrations _ _ (algebraModel T hT).categoryWithFibrations
        (algebraModel T hT).categoryWithWeakEquivalences =
      (trivialFibrations M).inverseImage T.forget :=
  (inverseImage_inf T.forget (fibrations M) (weakEquivalences M)).symm

lemma trivialCofibrations_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialCofibrations _ _ (coalgebraModel P hP).categoryWithCofibrations
        (coalgebraModel P hP).categoryWithWeakEquivalences =
      (trivialCofibrations M).inverseImage P.forget := by
  let _ : IsLocallyPresentable.{w} P.Coalgebra := P.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((cofibrations M).inverseImage P.forget)
      ((cofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialCofibrations M).inverseImage P.forget)
      ((trivialCofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.trivialCofibrations_leftInduced P.forget hP

lemma trivialFibrations_coalgebraModel (P : Comonad M) [(P : M ⥤ M).IsAccessible.{w}]
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialFibrations _ _ (coalgebraModel P hP).categoryWithFibrations
        (coalgebraModel P hP).categoryWithWeakEquivalences =
      ((cofibrations M).inverseImage P.forget).rlp := by
  let _ : IsLocallyPresentable.{w} P.Coalgebra := P.isLocallyPresentable
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((cofibrations M).inverseImage P.forget)
      ((cofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} M)
  let _ : HasFactorization ((trivialCofibrations M).inverseImage P.forget)
      ((trivialCofibrations M).inverseImage P.forget).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ P.forget)
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.trivialFibrations_leftInduced P.forget hP

/-- Right-induced acyclicity for bialgebras, obtained from algebra and coalgebra acyclicity. -/
theorem rightBialgebra_acyclicity {T : Monad M}
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
    ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp ≤
      (weakEquivalences P.Coalgebra).inverseImage (forgetAlgebra χ) := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  intro X Y i hi hi'
  rw [weakEquivalences_coalgebraModel]
  -- Inverse-image membership is a property of the underlying base map.
  change (weakEquivalences M) ((forgetAlgebra χ ⋙ P.forget).map hi)
  change (weakEquivalences M) (T.forget.map ((forgetCoalgebra χ).map hi))
  apply hT
  intro A B q hq
  apply (forgetCoalgebraAdj χ).hasLiftingProperty_iff hi q |>.2
  apply hi'
  rw [fibrations_coalgebraModel]
  -- Unfold inverse-image membership before computing the forgetful map.
  change ((trivialCofibrations M).inverseImage P.forget).rlp
    ((forgetAlgebra χ).map ((cofree χ).map q))
  rw [show (forgetAlgebra χ).map ((cofree χ).map q) =
    (T.forget ⋙ P.cofree).map q from cofree_forgetAlgebra_map χ q]
  intro A' B' j hj
  apply (P.adj.hasLiftingProperty_iff j (T.forget.map q)).1
  have hq' : (trivialCofibrations M).rlp (T.forget.map q) := by
    rw [trivialCofibrations_rlp M]
    exact hq
  exact hq' _ hj

/-- Left-induced acyclicity for bialgebras, obtained from algebra and coalgebra acyclicity. -/
theorem leftBialgebra_acyclicity {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M}
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    let _ : ModelCategory T.Algebra := algebraModel T hT
    ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp ≤
      (weakEquivalences T.Algebra).inverseImage (forgetCoalgebra χ) := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  intro X Y q hq hq'
  rw [weakEquivalences_algebraModel]
  -- Inverse-image membership is a property of the underlying base map.
  change (weakEquivalences M) ((forgetCoalgebra χ ⋙ T.forget).map hq)
  change (weakEquivalences M) (P.forget.map ((forgetAlgebra χ).map hq))
  apply hP
  intro A B j hj
  apply (freeAdj χ).hasLiftingProperty_iff j hq |>.1
  apply hq'
  rw [cofibrations_algebraModel]
  -- Unfold inverse-image membership before computing the forgetful map.
  change ((trivialFibrations M).inverseImage T.forget).llp
    ((forgetCoalgebra χ).map ((free χ).map j))
  rw [show (forgetCoalgebra χ).map ((free χ).map j) =
    (P.forget ⋙ T.free).map j from free_forgetCoalgebra_map χ j]
  intro A' B' p hp
  apply (T.adj.hasLiftingProperty_iff (P.forget.map j) p).2
  have hp' : (cofibrations M).rlp (T.forget.map p) := by
    rw [cofibrations_rlp M]
    exact hp
  exact hp' _ hj

/-- The right-induced model structure on bialgebras, constructed from coalgebras. -/
@[instance_reducible]
noncomputable def rightInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    ModelCategory χ.Bialgebra := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  let _ : IsAccessibleModel.{w} P.Coalgebra := isAccessibleModel_coalgebraModel P hP
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} P.Coalgebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} P.Coalgebra)
  let _ : HasFactorization ((trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp
      ((trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ)) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hI (forgetAlgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp
      ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ (forgetAlgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.rightInduced (forgetAlgebra χ) (rightBialgebra_acyclicity χ hT hP)

/-- The left-induced model structure on bialgebras, constructed from algebras. -/
@[instance_reducible]
noncomputable def leftInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    ModelCategory χ.Bialgebra := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  let _ : IsAccessibleModel.{w} T.Algebra := isAccessibleModel_algebraModel T hT
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let _ : HasFactorization ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.leftInduced (forgetCoalgebra χ) (leftBialgebra_acyclicity χ hT hP)

/-- The right-induced bialgebra model structure is accessible. -/
theorem isAccessibleModel_rightInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @IsAccessibleModel.{w} χ.Bialgebra _ (rightInducedBialgebra χ hT hP) := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  let _ : IsAccessibleModel.{w} P.Coalgebra := isAccessibleModel_coalgebraModel P hP
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} P.Coalgebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} P.Coalgebra)
  let _ : HasFactorization ((trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp
      ((trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ)) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hI (forgetAlgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp
      ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ (forgetAlgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.isAccessibleModel_rightInduced (forgetAlgebra χ)
    (rightBialgebra_acyclicity χ hT hP)

/-- The left-induced bialgebra model structure is accessible. -/
theorem isAccessibleModel_leftInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @IsAccessibleModel.{w} χ.Bialgebra _ (leftInducedBialgebra χ hT hP) := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  let _ : IsAccessibleModel.{w} T.Algebra := isAccessibleModel_algebraModel T hT
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let _ : HasFactorization ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.isAccessibleModel_leftInduced (forgetCoalgebra χ)
    (leftBialgebra_acyclicity χ hT hP)

@[simp]
lemma weakEquivalences_rightInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @weakEquivalences _ _ (rightInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      ((weakEquivalences M).inverseImage P.forget).inverseImage (forgetAlgebra χ) := rfl

@[simp]
lemma cofibrations_rightInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @cofibrations _ _ (rightInducedBialgebra χ hT hP).categoryWithCofibrations =
      (((cofibrations M).inverseImage P.forget).rlp.inverseImage
        (forgetAlgebra χ)).llp := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  change ((trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp = _
  rw [trivialFibrations_coalgebraModel]

@[simp]
lemma fibrations_rightInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @fibrations _ _ (rightInducedBialgebra χ hT hP).categoryWithFibrations =
      ((trivialCofibrations M).inverseImage P.forget).rlp.inverseImage
        (forgetAlgebra χ) := rfl

lemma trivialCofibrations_rightInducedBialgebra {T : Monad M}
    [(T : M ⥤ M).IsAccessible.{w}] {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialCofibrations _ _ (rightInducedBialgebra χ hT hP).categoryWithCofibrations
        (rightInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      (((trivialCofibrations M).inverseImage P.forget).rlp.inverseImage
        (forgetAlgebra χ)).llp := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  let _ : IsAccessibleModel.{w} P.Coalgebra := isAccessibleModel_coalgebraModel P hP
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} P.Coalgebra)
  let _ : HasFactorization ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)).llp
      ((fibrations P.Coalgebra).inverseImage (forgetAlgebra χ)) :=
    (MorphismProperty.isAccessibleWFS_rightLifted hJ (forgetAlgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact rightInduced_trivialCofibrations_eq (forgetAlgebra χ)
    (rightBialgebra_acyclicity χ hT hP)

lemma trivialFibrations_rightInducedBialgebra {T : Monad M}
    [(T : M ⥤ M).IsAccessible.{w}] {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialFibrations _ _ (rightInducedBialgebra χ hT hP).categoryWithFibrations
        (rightInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      ((cofibrations M).inverseImage P.forget).rlp.inverseImage
        (forgetAlgebra χ) := by
  let _ : ModelCategory P.Coalgebra := coalgebraModel P hP
  change (trivialFibrations P.Coalgebra).inverseImage (forgetAlgebra χ) = _
  rw [trivialFibrations_coalgebraModel]

@[simp]
lemma weakEquivalences_leftInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @weakEquivalences _ _ (leftInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      ((weakEquivalences M).inverseImage T.forget).inverseImage (forgetCoalgebra χ) := rfl

@[simp]
lemma cofibrations_leftInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @cofibrations _ _ (leftInducedBialgebra χ hT hP).categoryWithCofibrations =
      ((trivialFibrations M).inverseImage T.forget).llp.inverseImage
        (forgetCoalgebra χ) := rfl

@[simp]
lemma fibrations_leftInducedBialgebra {T : Monad M} [(T : M ⥤ M).IsAccessible.{w}]
    {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @fibrations _ _ (leftInducedBialgebra χ hT hP).categoryWithFibrations =
      (((fibrations M).inverseImage T.forget).llp.inverseImage
        (forgetCoalgebra χ)).rlp := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  change ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp = _
  rw [trivialCofibrations_algebraModel]

lemma trivialCofibrations_leftInducedBialgebra {T : Monad M}
    [(T : M ⥤ M).IsAccessible.{w}] {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialCofibrations _ _ (leftInducedBialgebra χ hT hP).categoryWithCofibrations
        (leftInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      ((fibrations M).inverseImage T.forget).llp.inverseImage
        (forgetCoalgebra χ) := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  let _ : IsAccessibleModel.{w} T.Algebra := isAccessibleModel_algebraModel T hT
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let _ : HasFactorization ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  rw [ModelCategory.trivialCofibrations_leftInduced (forgetCoalgebra χ)
    (leftBialgebra_acyclicity χ hT hP)]
  rw [trivialCofibrations_algebraModel]

lemma trivialFibrations_leftInducedBialgebra {T : Monad M}
    [(T : M ⥤ M).IsAccessible.{w}] {P : Comonad M} [(P : M ⥤ M).IsAccessible.{w}]
    (χ : CategoryTheory.DistributiveLaw T P)
    (hT : ((fibrations M).inverseImage T.forget).llp ≤
      (weakEquivalences M).inverseImage T.forget)
    (hP : ((cofibrations M).inverseImage P.forget).rlp ≤
      (weakEquivalences M).inverseImage P.forget) :
    @trivialFibrations _ _ (leftInducedBialgebra χ hT hP).categoryWithFibrations
        (leftInducedBialgebra χ hT hP).categoryWithWeakEquivalences =
      (((trivialFibrations M).inverseImage T.forget).llp.inverseImage
        (forgetCoalgebra χ)).rlp := by
  let _ : ModelCategory T.Algebra := algebraModel T hT
  let _ : IsAccessibleModel.{w} T.Algebra := isAccessibleModel_algebraModel T hT
  let _ : IsLocallyPresentable.{w} χ.Bialgebra := isLocallyPresentable χ
  let hI := IsAccessibleModel.isAccessibleWFS_cofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let hJ := IsAccessibleModel.isAccessibleWFS_trivialCofibrations
    (inferInstance : IsAccessibleModel.{w} T.Algebra)
  let _ : HasFactorization ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((cofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hI (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  let _ : HasFactorization ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ))
      ((trivialCofibrations T.Algebra).inverseImage (forgetCoalgebra χ)).rlp :=
    (MorphismProperty.isAccessibleWFS_leftLifted hJ (forgetCoalgebra χ))
      |>.isWeakFactorizationSystem.hasFactorization
  exact ModelCategory.trivialFibrations_leftInduced (forgetCoalgebra χ)
    (leftBialgebra_acyclicity χ hT hP)

end ModelCategory

end HomotopicalAlgebra
