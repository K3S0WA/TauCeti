import TauCeti.AlgebraicTopology.ModelCategory.QuillenEquivalence

open CategoryTheory MorphismProperty
open HomotopicalAlgebra

universe v v' v'' v''' u u' u'' u'''

namespace StatementCheck

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}
  {HC : Type u''} [Category.{v''} HC] {HD : Type u'''} [Category.{v'''} HD]
  (LC : C ⥤ HC) [LC.IsLocalization (weakEquivalences C)]
  (LD : D ⥤ HD) [LD.IsLocalization (weakEquivalences D)]

/-- The named localizer and the defining localized-equivalence formulation. -/
theorem localizer_form (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔ adj.cofibrantLocalizerMorphism.IsLocalizedEquivalence :=
  adj.isQuillenEquivalence_iff_isLocalizedEquivalence

/-- Both total derived functors are equivalences, hence the derived adjoint equivalence. -/
theorem derived_form (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      (Quillen.totalLeftDerived LC LD F).IsEquivalence ∧
        (Quillen.totalRightDerived LC LD adj).IsEquivalence :=
  adj.isQuillenEquivalence_iff_derived_isEquivalence LC LD

/-- The restricted derived unit/counit conditions. -/
theorem derived_unit_counit_form (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X →
        IsIso ((Quillen.derived LC LD adj).unit.app (LC.obj X))) ∧
      (∀ Y : D, IsFibrant Y →
        IsIso ((Quillen.derived LC LD adj).counit.app (LD.obj Y))) :=
  adj.isQuillenEquivalence_iff_derived_unit_counit LC LD

/-- The exact direct adjunct criterion. -/
theorem adjunct_form (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔ ∀ {X : C} {Y : D}, IsCofibrant X → IsFibrant Y →
      ∀ f : F.obj X ⟶ Y, WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y) f) :=
  adj.isQuillenEquivalence_iff_weakEquivalence_homEquiv

/-- Hovey's replacement-composite conditions. -/
theorem replacement_form (adj : F ⊣ G) [IsLeftQuillen F] :
    adj.IsQuillenEquivalence ↔
      (∀ X : C, IsCofibrant X → WeakEquivalence (adj.fibrantReplacementUnit X)) ∧
      (∀ Y : D, IsFibrant Y → WeakEquivalence (adj.cofibrantReplacementCounit Y)) :=
  adj.isQuillenEquivalence_iff_replacement_weakEquivalences

end StatementCheck
