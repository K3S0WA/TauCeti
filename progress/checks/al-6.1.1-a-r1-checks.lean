/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.EquifierAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.AlgebraAccessible
public import TauCeti.CategoryTheory.Presentable.CoalgebraAccessible

/-!
# Consumers of the cardinal-free accessible limit theorem

These ordinary-import checks apply every construction and every projection or forgetful functor to
identity functors on `Type`. Each construction is also supplied with an explicit object, so the
checks do not merely infer instances for a potentially empty category.
-/

public section

namespace AccessibleLimitTheoremConsumer

open CategoryTheory Limits

/-- The identity inserter on `Type`, its projection, and an explicit object. -/
theorem type_identity_inserter :
    IsAccessibleCategory.{0} (Inserter (𝟭 (Type)) (𝟭 (Type))) ∧
      (Inserter.proj (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Inserter (𝟭 (Type)) (𝟭 (Type))) :=
  ⟨Inserter.Accessible.isAccessibleCategory_inserter,
    Inserter.Accessible.proj_isAccessible,
    ⟨{ obj := PUnit.{1}, hom := 𝟙 PUnit.{1} }⟩⟩

/-- The identity equifier on `Type`, its inclusion, and an explicit object. -/
theorem type_identity_equifier :
    IsAccessibleCategory.{0}
        (equifier (F := 𝟭 (Type)) (G := 𝟭 (Type))
          (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).FullSubcategory ∧
      (equifier (F := 𝟭 (Type)) (G := 𝟭 (Type))
        (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).ι.IsAccessible.{0} ∧
      Nonempty (equifier (F := 𝟭 (Type)) (G := 𝟭 (Type))
        (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).FullSubcategory :=
  ⟨EquifierAccessible.isAccessibleCategory_equifier (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type))),
    EquifierAccessible.equifier_ι_isAccessible (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type))),
    ⟨⟨PUnit.{1}, mem_equifier _ _ rfl⟩⟩⟩

/-- The identity categorical pullback on `Type`, both projections, and an explicit object. -/
theorem type_identity_categoricalPullback :
    IsAccessibleCategory.{0} (CategoricalPullback (𝟭 (Type)) (𝟭 (Type))) ∧
      (CategoricalPullback.π₁ (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      (CategoricalPullback.π₂ (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (CategoricalPullback (𝟭 (Type)) (𝟭 (Type))) :=
  ⟨CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _,
    CategoricalPullbackAccessible.π₁_isAccessible _ _,
    CategoricalPullbackAccessible.π₂_isAccessible _ _,
    ⟨{ fst := PUnit.{1}, snd := PUnit.{1}, iso := Iso.refl PUnit.{1} }⟩⟩

/-- Identity endofunctor algebras on `Type`, their forgetful functor, and an explicit algebra. -/
theorem type_identity_endofunctor_algebra :
    IsAccessibleCategory.{0} (Endofunctor.Algebra (𝟭 (Type))) ∧
      (Endofunctor.Algebra.forget (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Endofunctor.Algebra (𝟭 (Type))) :=
  ⟨Endofunctor.Algebra.isAccessibleCategory _,
    Endofunctor.Algebra.forget_isAccessible _,
    ⟨{ a := PUnit.{1}, str := 𝟙 PUnit.{1} }⟩⟩

/-- Identity pointed-endofunctor algebras on `Type` and their forgetful functor. -/
theorem type_identity_pointed_algebra :
    IsAccessibleCategory.{0}
        (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      (PointedEndofunctor.Algebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsAccessible.{0} ∧
      Nonempty (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) :=
  ⟨PointedEndofunctor.Algebra.isAccessibleCategory _ _,
    PointedEndofunctor.Algebra.forget_isAccessible _ _,
    ⟨PointedEndofunctor.Algebra.identity PUnit.{1}⟩⟩

/-- Identity monad algebras on `Type`, their forgetful functor, and an explicit algebra. -/
theorem type_identity_monad_algebra :
    IsAccessibleCategory.{0} (Monad.id (Type)).Algebra ∧
      (Monad.id (Type)).forget.IsAccessible.{0} ∧ Nonempty (Monad.id (Type)).Algebra := by
  let _ : ((Monad.id (Type) : Monad (Type)) : (Type) ⥤ (Type)).IsAccessible.{0} := by
    change (𝟭 (Type)).IsAccessible.{0}
    infer_instance
  exact ⟨Monad.isAccessibleCategory _, Monad.forget_isAccessible _,
    ⟨{ A := PUnit.{1}, a := 𝟙 PUnit.{1},
       unit := by simp [Monad.id], assoc := by simp [Monad.id] }⟩⟩

/-- Identity endofunctor coalgebras on `Type` and their forgetful functor. -/
theorem type_identity_endofunctor_coalgebra :
    IsAccessibleCategory.{0} (Endofunctor.Coalgebra (𝟭 (Type))) ∧
      (Endofunctor.Coalgebra.forget (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Endofunctor.Coalgebra (𝟭 (Type))) :=
  ⟨Endofunctor.Coalgebra.isAccessibleCategory _,
    Endofunctor.Coalgebra.forget_isAccessible _,
    ⟨{ V := PUnit.{1}, str := 𝟙 PUnit.{1} }⟩⟩

/-- Identity copointed-endofunctor coalgebras on `Type` and their forgetful functor. -/
theorem type_identity_copointed_coalgebra :
    IsAccessibleCategory.{0}
        (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      (CopointedEndofunctor.Coalgebra.forget
        (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsAccessible.{0} ∧
      Nonempty (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) :=
  ⟨CopointedEndofunctor.Coalgebra.isAccessibleCategory _ _,
    CopointedEndofunctor.Coalgebra.forget_isAccessible _ _,
    ⟨CopointedEndofunctor.Coalgebra.identity PUnit.{1}⟩⟩

/-- Identity comonad coalgebras on `Type`, their forgetful functor, and an explicit coalgebra. -/
theorem type_identity_comonad_coalgebra :
    IsAccessibleCategory.{0} (Comonad.id (Type)).Coalgebra ∧
      (Comonad.id (Type)).forget.IsAccessible.{0} ∧ Nonempty (Comonad.id (Type)).Coalgebra := by
  let _ : ((Comonad.id (Type) : Comonad (Type)) : (Type) ⥤ (Type)).IsAccessible.{0} := by
    change (𝟭 (Type)).IsAccessible.{0}
    infer_instance
  exact ⟨Comonad.isAccessibleCategory _, Comonad.forget_isAccessible _,
    ⟨{ A := PUnit.{1}, a := 𝟙 PUnit.{1},
       counit := by simp [Comonad.id], coassoc := by simp [Comonad.id] }⟩⟩

end AccessibleLimitTheoremConsumer
