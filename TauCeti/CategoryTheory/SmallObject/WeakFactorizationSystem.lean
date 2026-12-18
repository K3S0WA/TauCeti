/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Weak factorization systems from factorization data

For every class `T`, factorizations into `T.rlp.llp` followed by `T.rlp` give a weak factorization
system on the same two classes. The small object argument supplies this setting, but only the
factorization hypothesis is used here.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- If every morphism factors as a morphism in `T.rlp.llp` followed by one in `T.rlp`, then these
two classes form a weak factorization system. -/
lemma isWeakFactorizationSystem_llp_rlp (T : MorphismProperty C)
    [HasFactorization T.rlp.llp T.rlp] : IsWeakFactorizationSystem T.rlp.llp T.rlp :=
  { rlp := rlp_llp_rlp T, llp := rfl }

end CategoryTheory.MorphismProperty
