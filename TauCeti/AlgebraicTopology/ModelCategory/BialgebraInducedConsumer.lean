/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.BialgebraInduced
public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer

/-!
# Ordinary-import checks for induced bialgebra models

The identity distributive law on `Type w` instantiates both induced bialgebra model
structures. The checks use an arbitrary accessible model structure and retain both original
acyclicity hypotheses, so the consumer is non-vacuous without introducing a new model category.
-/

public section

namespace HomotopicalAlgebra.BialgebraInducedConsumer

open CategoryTheory Limits MorphismProperty CategoryTheory.DistributiveLaw.Bialgebra
open HomotopicalAlgebra.AccessibleModelConsumer

universe w

-- The identity monad and comonad both have the identity endofunctor.
local instance : ((Monad.id (Type w) : Monad (Type w)) :
    (Type w) ⥤ (Type w)).IsAccessible.{w} := by
  change (𝟭 (Type w)).IsAccessible.{w}
  infer_instance

local instance : ((Comonad.id (Type w) : Comonad (Type w)) :
    (Type w) ⥤ (Type w)).IsAccessible.{w} := by
  change (𝟭 (Type w)).IsAccessible.{w}
  infer_instance

section General

variable [ModelCategory (Type w)] [IsAccessibleModel.{w} (Type w)]

variable (hT : ((fibrations (Type w)).inverseImage (Monad.id (Type w)).forget).llp ≤
  (weakEquivalences (Type w)).inverseImage (Monad.id (Type w)).forget)
variable (hP : ((cofibrations (Type w)).inverseImage (Comonad.id (Type w)).forget).rlp ≤
  (weakEquivalences (Type w)).inverseImage (Comonad.id (Type w)).forget)

/-- The identity law gives an accessible right-induced bialgebra model on `Type w`. -/
theorem type_rightInducedBialgebra_accessible :
    @IsAccessibleModel.{w}
      (DistributiveLaw.Bialgebra (DistributiveLaw.id (C := Type w))) _
      (ModelCategory.rightInducedBialgebra (DistributiveLaw.id (C := Type w)) hT hP) :=
  ModelCategory.isAccessibleModel_rightInducedBialgebra
    (DistributiveLaw.id (C := Type w)) hT hP

/-- The identity law gives an accessible left-induced bialgebra model on `Type w`. -/
theorem type_leftInducedBialgebra_accessible :
    @IsAccessibleModel.{w}
      (DistributiveLaw.Bialgebra (DistributiveLaw.id (C := Type w))) _
      (ModelCategory.leftInducedBialgebra (DistributiveLaw.id (C := Type w)) hT hP) :=
  ModelCategory.isAccessibleModel_leftInducedBialgebra
    (DistributiveLaw.id (C := Type w)) hT hP

/-- Weak equivalences in the right-induced identity example are created by the forgetful square. -/
theorem type_rightInducedBialgebra_weakEquivalences :
    @weakEquivalences _ _
      (ModelCategory.rightInducedBialgebra (DistributiveLaw.id (C := Type w))
        hT hP).categoryWithWeakEquivalences =
      ((weakEquivalences (Type w)).inverseImage (Comonad.id (Type w)).forget).inverseImage
        (forgetAlgebra (DistributiveLaw.id (C := Type w))) :=
  ModelCategory.weakEquivalences_rightInducedBialgebra
    (DistributiveLaw.id (C := Type w)) hT hP

/-- Trivial fibrations in the left-induced identity example are the computed lifting class. -/
theorem type_leftInducedBialgebra_trivialFibrations :
    @trivialFibrations _ _
      (ModelCategory.leftInducedBialgebra (DistributiveLaw.id (C := Type w))
        hT hP).categoryWithFibrations
      (ModelCategory.leftInducedBialgebra (DistributiveLaw.id (C := Type w))
        hT hP).categoryWithWeakEquivalences =
      (((trivialFibrations (Type w)).inverseImage (Monad.id (Type w)).forget).llp.inverseImage
        (forgetCoalgebra (DistributiveLaw.id (C := Type w)))).rlp :=
  ModelCategory.trivialFibrations_leftInducedBialgebra
    (DistributiveLaw.id (C := Type w)) hT hP

end General

#check @type_rightInducedBialgebra_accessible
#check @type_leftInducedBialgebra_accessible
#check @type_rightInducedBialgebra_weakEquivalences
#check @type_leftInducedBialgebra_trivialFibrations

#print axioms type_rightInducedBialgebra_accessible
#print axioms type_leftInducedBialgebra_accessible
#print axioms type_rightInducedBialgebra_weakEquivalences
#print axioms type_leftInducedBialgebra_trivialFibrations

end HomotopicalAlgebra.BialgebraInducedConsumer
