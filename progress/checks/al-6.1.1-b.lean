/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.CommonCardinal
public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.EquifierAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.AlgebraAccessible
public import TauCeti.CategoryTheory.Presentable.CoalgebraAccessible

/-!
# The cardinal-free accessible limit theorem

Accessible categories and accessible functors have accessible inserters, equifiers, categorical
pullbacks, and categories of algebras and coalgebras. Their projections, inclusions, and forgetful
functors are accessible. These results eliminate the cardinals from AccessibleLimits §6.1.1 by
choosing common chain data and uniformizing at a sharply larger regular cardinal.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w

namespace Inserter.Accessible

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}

/-- **AccessibleLimits §6.1.1**: the inserter of accessible functors is accessible. -/
theorem isAccessibleCategory_inserter [IsAccessibleCategory.{w} K]
    [IsAccessibleCategory.{w} L] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Inserter F G) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, hL, hF, hG, hFP, hGP,
    hchainK, hchainL, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_pair F G
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainK
  let _ := hchainL
  let _ := hchainF
  let _ := hchainG
  exact ⟨kap, hkap, isCardinalAccessibleCategory_inserter kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The projection from an inserter of accessible functors is accessible. -/
theorem proj_isAccessible [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] : (Inserter.proj F G).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, hL, hF, hG, hFP, hGP,
    hchainK, hchainL, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_pair F G
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainK
  let _ := hchainL
  let _ := hchainF
  let _ := hchainG
  exact Functor.isAccessible_of_isCardinalAccessible (Inserter.proj F G) kap

end Inserter.Accessible

namespace EquifierAccessible

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}

/-- **AccessibleLimits §6.1.1**: an equifier of accessible functors is accessible. -/
theorem isAccessibleCategory_equifier (φ ψ : F ⟶ G) [IsAccessibleCategory.{w} K]
    [IsAccessibleCategory.{w} L] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (equifier φ ψ).FullSubcategory := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, hL, hF, hG, hFP, hGP,
    hchainK, hchainL, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_pair F G
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainK
  let _ := hchainL
  let _ := hchainF
  let _ := hchainG
  exact ⟨kap, hkap, isCardinalAccessibleCategory_equifier kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt φ ψ⟩

/-- The inclusion of an equifier of accessible functors is accessible. -/
theorem equifier_ι_isAccessible (φ ψ : F ⟶ G) [IsAccessibleCategory.{w} K]
    [IsAccessibleCategory.{w} L] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (equifier φ ψ).ι.IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, hL, hF, hG, hFP, hGP,
    hchainK, hchainL, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_pair F G
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainK
  let _ := hchainL
  let _ := hchainF
  let _ := hchainG
  exact Functor.isAccessible_of_isCardinalAccessible (equifier φ ψ).ι kap

end EquifierAccessible

namespace CategoricalPullbackAccessible

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- **AccessibleLimits §6.1.1**: the actual categorical pullback is accessible. -/
theorem isAccessibleCategory_categoricalPullback [IsAccessibleCategory.{w} A]
    [IsAccessibleCategory.{w} B] [IsAccessibleCategory.{w} C]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (CategoricalPullback F G) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hA, hB, hC, hF, hG, hFP, hGP,
    hchainA, hchainB, hchainC, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_cospan F G
  let _ := hlam
  let _ := hkap
  let _ := hA
  let _ := hB
  let _ := hC
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainA
  let _ := hchainB
  let _ := hchainC
  let _ := hchainF
  let _ := hchainG
  exact ⟨kap, hkap, isCardinalAccessibleCategory_categoricalPullback F G kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The first projection of a categorical pullback of accessible functors is accessible. -/
theorem π₁_isAccessible [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B]
    [IsAccessibleCategory.{w} C] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (CategoricalPullback.π₁ F G).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hA, hB, hC, hF, hG, hFP, hGP,
    hchainA, hchainB, hchainC, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_cospan F G
  let _ := hlam
  let _ := hkap
  let _ := hA
  let _ := hB
  let _ := hC
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainA
  let _ := hchainB
  let _ := hchainC
  let _ := hchainF
  let _ := hchainG
  let _ := π₁_isCardinalAccessible F G kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt
  exact Functor.isAccessible_of_isCardinalAccessible (CategoricalPullback.π₁ F G) kap

/-- The second projection of a categorical pullback of accessible functors is accessible. -/
theorem π₂_isAccessible [IsAccessibleCategory.{w} A] [IsAccessibleCategory.{w} B]
    [IsAccessibleCategory.{w} C] [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    (CategoricalPullback.π₂ F G).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hA, hB, hC, hF, hG, hFP, hGP,
    hchainA, hchainB, hchainC, hchainF, hchainG⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal_cospan F G
  let _ := hlam
  let _ := hkap
  let _ := hA
  let _ := hB
  let _ := hC
  let _ := hF
  let _ := hG
  let _ := hFP
  let _ := hGP
  let _ := hchainA
  let _ := hchainB
  let _ := hchainC
  let _ := hchainF
  let _ := hchainG
  let _ := π₂_isCardinalAccessible F G kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt
  exact Functor.isAccessible_of_isCardinalAccessible (CategoricalPullback.π₂ F G) kap

end CategoricalPullbackAccessible

namespace Endofunctor.Algebra

variable {K : Type*} [Category* K] (T : K ⥤ K)

/-- **AccessibleLimits §6.1.1**: algebras for an accessible endofunctor are accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [T.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Algebra T) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal T
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact ⟨kap, hkap, isCardinalAccessibleCategory T kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from algebras for an accessible endofunctor is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [T.IsAccessible.{w}] :
    (forget T).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal T
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact Functor.isAccessible_of_isCardinalAccessible (forget T) kap

end Endofunctor.Algebra

namespace PointedEndofunctor.Algebra

variable {K : Type*} [Category* K] (R : K ⥤ K) (η : 𝟭 K ⟶ R)

/-- **AccessibleLimits §6.1.1**: algebras for an accessible pointed endofunctor are accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [R.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Algebra R η) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hR, hRP, hchainK, -, hchainR⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal R
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hR
  let _ := hRP
  let _ := hchainK
  let _ := hchainR
  exact ⟨kap, hkap, isCardinalAccessibleCategory R η kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from pointed-endofunctor algebras is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [R.IsAccessible.{w}] :
    (forget R η).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hR, hRP, hchainK, -, hchainR⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal R
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hR
  let _ := hRP
  let _ := hchainK
  let _ := hchainR
  exact Functor.isAccessible_of_isCardinalAccessible (forget R η) kap

end PointedEndofunctor.Algebra

namespace Monad

variable {K : Type*} [Category* K] (T : Monad K)

/-- **AccessibleLimits §6.1.1**: Eilenberg–Moore algebras for an accessible monad are
accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [(T : K ⥤ K).IsAccessible.{w}] :
    IsAccessibleCategory.{w} T.Algebra := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal (T : K ⥤ K)
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact ⟨kap, hkap, isCardinalAccessibleCategory T kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from algebras for an accessible monad is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [(T : K ⥤ K).IsAccessible.{w}] :
    T.forget.IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal (T : K ⥤ K)
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact Functor.isAccessible_of_isCardinalAccessible T.forget kap

end Monad

namespace Endofunctor.Coalgebra

variable {K : Type*} [Category* K] (T : K ⥤ K)

/-- **AccessibleLimits §6.1.1**: coalgebras for an accessible endofunctor are accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [T.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Coalgebra T) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal T
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact ⟨kap, hkap, isCardinalAccessibleCategory T kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from coalgebras for an accessible endofunctor is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [T.IsAccessible.{w}] :
    (forget T).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal T
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact Functor.isAccessible_of_isCardinalAccessible (forget T) kap

end Endofunctor.Coalgebra

namespace CopointedEndofunctor.Coalgebra

variable {K : Type*} [Category* K] (L : K ⥤ K) (ε : L ⟶ 𝟭 K)

/-- **AccessibleLimits §6.1.1**: coalgebras for an accessible copointed endofunctor are
accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [L.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (Coalgebra L ε) := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hL, hLP, hchainK, -, hchainL⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal L
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hLP
  let _ := hchainK
  let _ := hchainL
  exact ⟨kap, hkap, isCardinalAccessibleCategory L ε kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from copointed-endofunctor coalgebras is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [L.IsAccessible.{w}] :
    (forget L ε).IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hL, hLP, hchainK, -, hchainL⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal L
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hL
  let _ := hLP
  let _ := hchainK
  let _ := hchainL
  exact Functor.isAccessible_of_isCardinalAccessible (forget L ε) kap

end CopointedEndofunctor.Coalgebra

namespace Comonad

variable {K : Type*} [Category* K] (T : Comonad K)

/-- **AccessibleLimits §6.1.1**: Eilenberg–Moore coalgebras for an accessible comonad are
accessible. -/
theorem isAccessibleCategory [IsAccessibleCategory.{w} K] [(T : K ⥤ K).IsAccessible.{w}] :
    IsAccessibleCategory.{w} T.Coalgebra := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal (T : K ⥤ K)
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact ⟨kap, hkap, isCardinalAccessibleCategory T kap lam
    (Cardinal.IsRegular.aleph0_le Fact.out) _h.lt⟩

/-- The forgetful functor from coalgebras for an accessible comonad is accessible. -/
theorem forget_isAccessible [IsAccessibleCategory.{w} K] [(T : K ⥤ K).IsAccessible.{w}] :
    T.forget.IsAccessible.{w} := by
  obtain ⟨lam, kap, hlam, hkap, _h, hK, -, hT, hTP, hchainK, -, hchainT⟩ :=
    IsCardinalAccessibleCategory.exists_common_cardinal (T : K ⥤ K)
  let _ := hlam
  let _ := hkap
  let _ := hK
  let _ := hT
  let _ := hTP
  let _ := hchainK
  let _ := hchainT
  exact Functor.isAccessible_of_isCardinalAccessible T.forget kap

end Comonad

end CategoryTheory
