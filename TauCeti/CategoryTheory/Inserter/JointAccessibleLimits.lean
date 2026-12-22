/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.AccessibleLimits
public import TauCeti.CategoryTheory.Presentable.Pi

/-!
# Accessible limits of joint inserters

For a regular `κ` and an arbitrary infinite `lam < κ`, the joint inserter of fewer than `κ` pairs
of `κ`-accessible functors is `κ`-accessible when every source functor preserves `κ`-presentable
objects. Its `κ`-presentable objects are detected by the underlying object, and its projection
preserves `κ`-filtered colimits and colimits of `lam`-chains, is conservative, and preserves and
reflects `κ`-presentable objects.

The two families are packed with `Functor.pi'`. The joint inserter is definitionally the ordinary
inserter of these packed functors, so the results of `Inserter.AccessibleLimits` apply after
supplying the product hypotheses from `Presentable.Pi`. No target functor is assumed to preserve
presentable objects.

## Main results

* `CategoryTheory.JointInserterAccessible.isCardinalAccessibleCategory_jointInserter`:
  accessibility.
* `CategoryTheory.JointInserterAccessible.isCardinalPresentable_jointInserter_iff`:
  presentability in the joint inserter is equivalent to presentability of the underlying object.
* `CategoryTheory.JointInserterAccessible.proj_isCardinalAccessible` and
  `CategoryTheory.JointInserterAccessible.proj_preservesColimitsOfShape_ord`: preservation by the
  projection.
* `CategoryTheory.JointInserterAccessible.proj_conservative`,
  `CategoryTheory.JointInserterAccessible.proj_preservesCardinalPresentable`, and
  `CategoryTheory.JointInserterAccessible.isCardinalPresentable_of_proj`: conservativity and
  preservation and reflection of presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Remark 4.6, p. 17.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w t

variable {K L : Type*} [Category* K] [Category* L]
variable {ι : Type t} {F G : ι → K ⥤ L}

/-- The joint inserter of a family of pairs of parallel functors is the ordinary inserter of the
functors obtained by packing each family into the product of their target categories. -/
abbrev jointInserter (F G : ι → K ⥤ L) : Type _ :=
  Inserter (Functor.pi' F) (Functor.pi' G)

/-- Construct a joint-inserter object from its underlying object and componentwise structure
morphisms. -/
def jointInserterMk (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) :
    jointInserter F G where
  obj := X
  hom := hom

/-- The `i`-th structure morphism of a joint-inserter object. -/
def jointInserterHom (X : jointInserter F G) (i : ι) : (F i).obj X.obj ⟶ (G i).obj X.obj :=
  X.hom i

@[simp]
lemma jointInserterMk_obj (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) :
    (jointInserterMk X hom).obj = X := rfl

@[simp]
lemma jointInserterMk_hom (X : K) (hom : ∀ i, (F i).obj X ⟶ (G i).obj X) (i : ι) :
    jointInserterHom (jointInserterMk X hom) i = hom i := rfl

/-- Every joint-inserter object is the constructor applied to its underlying object and
componentwise structure morphisms. -/
lemma jointInserterMk_eta (X : jointInserter F G) :
    jointInserterMk X.obj (jointInserterHom X) = X := by
  cases X
  rfl

/-- Construct a joint-inserter morphism from an underlying morphism satisfying the inserter square
at every component. -/
def jointInserterHomMk {X Y : jointInserter F G} (f : X.obj ⟶ Y.obj)
    (comm : ∀ i, (F i).map f ≫ jointInserterHom Y i =
      jointInserterHom X i ≫ (G i).map f) : X ⟶ Y where
  hom := f
  comm := funext comm

@[simp]
lemma jointInserterHomMk_hom {X Y : jointInserter F G} (f : X.obj ⟶ Y.obj)
    (comm : ∀ i, (F i).map f ≫ jointInserterHom Y i =
      jointInserterHom X i ≫ (G i).map f) :
    (jointInserterHomMk f comm).hom = f := rfl

/-- A joint-inserter morphism satisfies the inserter square componentwise. -/
lemma jointInserterHom_comm {X Y : jointInserter F G} (f : X ⟶ Y) (i : ι) :
    (F i).map f.hom ≫ jointInserterHom Y i =
      jointInserterHom X i ≫ (G i).map f.hom :=
  congrFun (Inserter.comm f) i

namespace JointInserterAccessible

/-- Under the `(κ, lam)` hypotheses, a joint inserter of fewer than `κ` pairs is `κ`-accessible
if every source functor preserves `κ`-presentable objects. -/
theorem isCardinalAccessibleCategory_jointInserter (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    IsCardinalAccessibleCategory (jointInserter F G) κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  exact Inserter.Accessible.isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- Presentability in a joint inserter of fewer than `κ` pairs is equivalent to presentability of
the underlying object in the ambient category. -/
theorem isCardinalPresentable_jointInserter_iff (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)]
    (X : jointInserter F G) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  exact Inserter.Accessible.isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ X

/-- The joint-inserter projection preserves `κ`-filtered colimits when every source functor is
`κ`-accessible. -/
instance proj_isCardinalAccessible (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory K κ] (F G : ι → K ⥤ L)
    [∀ i, (F i).IsCardinalAccessible κ] :
    (Inserter.proj (Functor.pi' F) (Functor.pi' G)).IsCardinalAccessible κ := by
  let _ := Functor.isCardinalAccessible_pi' F κ
  exact Inserter.Accessible.proj_isCardinalAccessible κ

/-- The joint-inserter projection preserves colimits of `lam`-chains when every source functor
preserves them. -/
instance proj_preservesColimitsOfShape_ord (lam : Cardinal.{w}) (F G : ι → K ⥤ L)
    [HasColimitsOfShape lam.ord.ToType K]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    PreservesColimitsOfShape lam.ord.ToType (Inserter.proj (Functor.pi' F) (Functor.pi' G)) := by
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  exact Inserter.Accessible.proj_preservesColimitsOfShape_ord lam

/-- The joint-inserter projection is conservative. -/
theorem proj_conservative (F G : ι → K ⥤ L) :
    (Inserter.proj (Functor.pi' F) (Functor.pi' G)).ReflectsIsomorphisms :=
  Inserter.Accessible.proj_conservative

/-- The joint-inserter projection preserves `κ`-presentable objects. -/
theorem proj_preservesCardinalPresentable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)] :
    (Inserter.proj (Functor.pi' F) (Functor.pi' G)).PreservesCardinalPresentable κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  exact Inserter.Accessible.proj_preservesCardinalPresentable κ lam hlam₀ hlamκ

/-- The joint-inserter projection reflects `κ`-presentable objects. -/
theorem isCardinalPresentable_of_proj (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
    [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)]
    (X : jointInserter F G) [IsCardinalPresentable X.obj κ] : IsCardinalPresentable X κ := by
  let _ : IsCardinalAccessibleCategory (∀ _ : ι, L) κ := isCardinalAccessibleCategory_pi hι
  let _ : HasColimitsOfShape lam.ord.ToType (∀ _ : ι, L) :=
    ⟨fun _ => Pi.hasColimitOfHasColimitCompEval⟩
  let _ := Functor.isCardinalAccessible_pi' F κ
  let _ := Functor.isCardinalAccessible_pi' G κ
  let _ := Functor.preservesCardinalPresentable_pi' F κ hι
  let _ := Functor.preservesColimitsOfShape_pi' F lam.ord.ToType
  let _ := Functor.preservesColimitsOfShape_pi' G lam.ord.ToType
  exact Inserter.Accessible.isCardinalPresentable_of_proj κ lam hlam₀ hlamκ X

end CategoryTheory.JointInserterAccessible
