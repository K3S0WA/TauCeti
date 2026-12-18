import TauCeti.CategoryTheory.MorphismProperty.AccessibleWFS
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Downstream checks for accessible weak factorization systems

This separate module imports only the candidate module and the locally-presentable instance for
types. It checks the public witness API and computes the identity-left factorization on a
non-isomorphism of types.
-/

open CategoryTheory

namespace CategoryTheory.MorphismProperty.AccessibleWFSChecks

/-- The constant map from a two-element type to a singleton, used as a non-isomorphism. -/
def boolToUnit : Bool ⟶ PUnit := ↾fun _ : Bool ↦ PUnit.unit

/-- The preceding map regarded as an object of the arrow category. -/
def booleanArrow : Arrow (Type 0) := Arrow.mk boolToUnit

example : ¬ IsIso boolToUnit := by
  rw [isIso_iff_bijective]
  intro h
  have hf : false = true := h.injective (by rfl)
  contradiction

example : (identityLeftFactorizationData (C := Type 0)).Z.obj booleanArrow = Bool := rfl

example : (identityLeftFactorizationData (C := Type 0)).i.app booleanArrow = 𝟙 Bool := rfl

example : (identityLeftFactorizationData (C := Type 0)).p.app booleanArrow = boolToUnit := rfl

example :
    (identityLeftFactorizationData (C := Type 0)).i.app booleanArrow ≫
      (identityLeftFactorizationData (C := Type 0)).p.app booleanArrow = booleanArrow.hom :=
  (identityLeftFactorizationData (C := Type 0)).fac_app

example : (isomorphisms (Type 0))
    ((identityLeftFactorizationData (C := Type 0)).i.app booleanArrow) :=
  (identityLeftFactorizationData (C := Type 0)).hi booleanArrow

example : (⊤ : MorphismProperty (Type 0))
    ((identityLeftFactorizationData (C := Type 0)).p.app booleanArrow) :=
  (identityLeftFactorizationData (C := Type 0)).hp booleanArrow

/-- A concrete accessible WFS instance, with the right class rather than the left class `⊤`. -/
example : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤ :=
  isAccessibleWFS_isomorphisms_top

/-- The non-vacuity hypothesis supplies the public factorization data projection. -/
noncomputable example (h : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤) :
    FunctorialFactorizationData (isomorphisms (Type 0)) ⊤ :=
  h.factorizationData

example (h : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤) :
    h.factorizationData.Z.IsAccessible.{0} :=
  h.factorizationData_Z_isAccessible

/-- The public ordinary factorization data can be consumed at any individual morphism. -/
noncomputable example (h : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤) :
    FactorizationData (isomorphisms (Type 0)) ⊤ :=
  h.ordinaryFactorizationData

example (h : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤)
    {X Y : Type 0} (f : X ⟶ Y) :
    (h.ordinaryFactorizationData f).i ≫ (h.ordinaryFactorizationData f).p = f :=
  (h.ordinaryFactorizationData f).fac

example (h : IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤) :
    HasFactorization (isomorphisms (Type 0)) ⊤ :=
  h.hasFactorization

/-- The pair `(⊤, ⊤)` is not a WFS on types: its `llp` equation would give the constant map
`boolToUnit` a lift against itself in the square with identity horizontal maps. -/
example : ¬ IsWeakFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ := by
  intro h
  have hf : (⊤ : MorphismProperty (Type 0)).llp boolToUnit := by
    rw [h.llp]
    trivial
  let _ : HasLiftingProperty boolToUnit boolToUnit := hf boolToUnit trivial
  let sq : CommSq (𝟙 Bool) boolToUnit boolToUnit (𝟙 PUnit) := ⟨by simp⟩
  have hfalse := ConcreteCategory.congr_hom (CommSq.fac_left sq) false
  have htrue := ConcreteCategory.congr_hom (CommSq.fac_left sq) true
  have : false = true := hfalse.symm.trans htrue
  contradiction

end CategoryTheory.MorphismProperty.AccessibleWFSChecks
