/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.AccessibleLimitTheorem

/-!
# Consumers of the cardinal-free accessible limit theorem

These ordinary-import checks instantiate every construction and structural functor with identity
data on `Type`. Every category is also shown to be nonempty by an explicit identity structure.
-/

public section

namespace AccessibleLimitTheoremConsumer

open CategoryTheory Limits

/-- The identity-on-`Type` inserter, its projection, and an explicit object. -/
theorem type_identity_inserter :
    IsAccessibleCategory.{0} (Inserter (𝟭 (Type)) (𝟭 (Type))) ∧
      (Inserter.proj (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Inserter (𝟭 (Type)) (𝟭 (Type))) := by
  refine ⟨Inserter.Accessible.isAccessibleCategory_inserter,
    Inserter.Accessible.proj_isAccessible, ?_⟩
  exact ⟨Inserter.mk (obj := PUnit.{1}) (𝟙 _)⟩

/-- The identity-on-`Type` equifier, its inclusion, and an explicit object. -/
theorem type_identity_equifier :
    IsAccessibleCategory.{0}
        (equifier (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).FullSubcategory ∧
      (equifier (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).ι.IsAccessible.{0} ∧
      Nonempty (equifier (𝟙 (𝟭 (Type))) (𝟙 (𝟭 (Type)))).FullSubcategory := by
  refine ⟨EquifierAccessible.isAccessibleCategory_equifier _ _,
    EquifierAccessible.equifier_ι_isAccessible _ _, ?_⟩
  exact ⟨⟨PUnit.{1}, mem_equifier _ _ rfl⟩⟩

/-- The identity-on-`Type` categorical pullback, both projections, and an explicit object. -/
theorem type_identity_categoricalPullback :
    IsAccessibleCategory.{0} (CategoricalPullback (𝟭 (Type)) (𝟭 (Type))) ∧
      (CategoricalPullback.π₁ (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      (CategoricalPullback.π₂ (𝟭 (Type)) (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (CategoricalPullback (𝟭 (Type)) (𝟭 (Type))) := by
  refine ⟨CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback _ _,
    CategoricalPullbackAccessible.π₁_isAccessible _ _,
    CategoricalPullbackAccessible.π₂_isAccessible _ _, ?_⟩
  exact ⟨{ fst := PUnit.{1}, snd := PUnit.{1}, iso := Iso.refl PUnit.{1} }⟩

/-- Identity endofunctor algebras on `Type`, their forgetful functor, and an explicit algebra. -/
theorem type_identity_endofunctor_algebra :
    IsAccessibleCategory.{0} (Endofunctor.Algebra (𝟭 (Type))) ∧
      (Endofunctor.Algebra.forget (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Endofunctor.Algebra (𝟭 (Type))) := by
  refine ⟨Endofunctor.Algebra.isAccessibleCategory _,
    Endofunctor.Algebra.forget_isAccessible _, ?_⟩
  exact ⟨{ a := PUnit.{1}, str := 𝟙 _ }⟩

/-- Identity pointed-endofunctor algebras on `Type` and their forgetful functor. -/
theorem type_identity_pointed_algebra :
    IsAccessibleCategory.{0}
        (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      (PointedEndofunctor.Algebra.forget (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsAccessible.{0} ∧
      Nonempty (PointedEndofunctor.Algebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) := by
  refine ⟨PointedEndofunctor.Algebra.isAccessibleCategory _ _,
    PointedEndofunctor.Algebra.forget_isAccessible _ _, ?_⟩
  exact ⟨PointedEndofunctor.Algebra.identity PUnit.{1}⟩

/-- Identity-monad algebras on `Type`, their forgetful functor, and an explicit algebra. -/
theorem type_identity_monad_algebra :
    IsAccessibleCategory.{0} (Monad.id (Type)).Algebra ∧
      (Monad.id (Type)).forget.IsAccessible.{0} ∧ Nonempty (Monad.id (Type)).Algebra := by
  let _ : ((Monad.id (Type) : Monad (Type)) : (Type) ⥤ (Type)).IsAccessible.{0} := by
    change (𝟭 (Type)).IsAccessible.{0}
    infer_instance
  refine ⟨Monad.isAccessibleCategory _, Monad.forget_isAccessible _, ?_⟩
  let X : (Monad.id (Type)).Algebra :=
    { A := PUnit.{1}
      a := 𝟙 PUnit.{1}
      unit := by simp [Monad.id]
      assoc := by simp [Monad.id] }
  exact ⟨X⟩

/-- Identity endofunctor coalgebras on `Type` and their forgetful functor. -/
theorem type_identity_endofunctor_coalgebra :
    IsAccessibleCategory.{0} (Endofunctor.Coalgebra (𝟭 (Type))) ∧
      (Endofunctor.Coalgebra.forget (𝟭 (Type))).IsAccessible.{0} ∧
      Nonempty (Endofunctor.Coalgebra (𝟭 (Type))) := by
  refine ⟨Endofunctor.Coalgebra.isAccessibleCategory _,
    Endofunctor.Coalgebra.forget_isAccessible _, ?_⟩
  exact ⟨{ V := PUnit.{1}, str := 𝟙 _ }⟩

/-- Identity copointed-endofunctor coalgebras on `Type` and their forgetful functor. -/
theorem type_identity_copointed_coalgebra :
    IsAccessibleCategory.{0}
        (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) ∧
      (CopointedEndofunctor.Coalgebra.forget
        (𝟭 (Type)) (𝟙 (𝟭 (Type)))).IsAccessible.{0} ∧
      Nonempty (CopointedEndofunctor.Coalgebra (𝟭 (Type)) (𝟙 (𝟭 (Type)))) := by
  refine ⟨CopointedEndofunctor.Coalgebra.isAccessibleCategory _ _,
    CopointedEndofunctor.Coalgebra.forget_isAccessible _ _, ?_⟩
  exact ⟨CopointedEndofunctor.Coalgebra.identity PUnit.{1}⟩

/-- Identity-comonad coalgebras on `Type`, their forgetful functor, and an explicit coalgebra. -/
theorem type_identity_comonad_coalgebra :
    IsAccessibleCategory.{0} (Comonad.id (Type)).Coalgebra ∧
      (Comonad.id (Type)).forget.IsAccessible.{0} ∧ Nonempty (Comonad.id (Type)).Coalgebra := by
  let _ : ((Comonad.id (Type) : Comonad (Type)) : (Type) ⥤ (Type)).IsAccessible.{0} := by
    change (𝟭 (Type)).IsAccessible.{0}
    infer_instance
  refine ⟨Comonad.isAccessibleCategory _, Comonad.forget_isAccessible _, ?_⟩
  let X : (Comonad.id (Type)).Coalgebra :=
    { A := PUnit.{1}
      a := 𝟙 PUnit.{1}
      counit := by simp [Comonad.id]
      coassoc := by simp [Comonad.id] }
  exact ⟨X⟩

end AccessibleLimitTheoremConsumer
