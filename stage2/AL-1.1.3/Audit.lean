/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Type
public import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Accessible products of categories

Universe-polymorphic componentwise colimits and presentability in products of categories.
-/

public section

namespace CategoryTheory

open Limits Opposite

universe w v u t j j'

namespace Pi

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type j} [Category.{j'} J] {F : J ⥤ ∀ i, C i}

/-- The component of a cocone in a product category. -/
@[expose] def componentCocone (c : Cocone F) (i : I) : Cocone (F ⋙ Pi.eval C i) where
  pt := c.pt i
  ι :=
    { app := fun j => c.ι.app j i
      naturality := fun _ _ f => congr($(c.ι.naturality f) i) }

@[simp] lemma componentCocone_pt (c : Cocone F) (i : I) : (componentCocone c i).pt = c.pt i := rfl

@[simp] lemma componentCocone_ι_app (c : Cocone F) (i : I) (j : J) :
    (componentCocone c i).ι.app j = c.ι.app j i := rfl

/-- Assemble componentwise cocones into a cocone in a product category. -/
@[expose] def coconeOfComponents (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).ι.naturality f }

@[simp] lemma coconeOfComponents_pt (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (i : I) :
    (coconeOfComponents c).pt i = (c i).pt := rfl

@[simp] lemma coconeOfComponents_ι_app (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coconeOfComponents c).ι.app j i = (c i).ι.app j := rfl

/-- A product of componentwise colimit cocones is a colimit cocone. -/
def isColimitCoconeOfComponents {c : ∀ i, Cocone (F ⋙ Pi.eval C i)}
    (hc : ∀ i, IsColimit (c i)) : IsColimit (coconeOfComponents c) where
  desc s i := (hc i).desc (componentCocone s i)
  fac s j := by
    funext i
    exact (hc i).fac (componentCocone s i) j
  uniq s m hm := by
    funext i
    exact (hc i).uniq (componentCocone s i) (m i) fun j => congr($(hm j) i)

/-- Evaluation at a component preserves a colimit cocone when all component colimits exist. -/
noncomputable def isColimitComponentCocone [∀ i, HasColimit (F ⋙ Pi.eval C i)]
    (c : Cocone F) (hc : IsColimit c) (i : I) : IsColimit (componentCocone c i) := by
  let d := coconeOfComponents (fun i => colimit.cocone (F ⋙ Pi.eval C i))
  let hd : IsColimit d := isColimitCoconeOfComponents (fun i => colimit.isColimit _)
  let e : c ≅ d := hc.uniqueUpToIso hd
  apply (colimit.isColimit (F ⋙ Pi.eval C i)).ofIsoColimit
  exact Cocone.ext (Pi.isoApp ((Cocone.forget F).mapIso e.symm) i)
    (fun j => congr($(e.inv.w j) i))

/-- Colimits in product categories may be computed componentwise. -/
theorem hasColimitOfHasColimitCompEval [∀ i, HasColimit (F ⋙ Pi.eval C i)] : HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfComponents fun _ => colimit.cocone _
      isColimit := isColimitCoconeOfComponents fun _ => colimit.isColimit _ }

/-- The product of componentwise object properties, represented by their product of
representatives. -/
@[expose] def generator {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (Q : ∀ i, ObjectProperty (C i)) : ObjectProperty (∀ i, C i) :=
  ObjectProperty.ofObj (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val)

/-- Elimination and introduction for membership in a product generator. -/
lemma mem_generator_iff {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {Q : ∀ i, ObjectProperty (C i)} (X : ∀ i, C i) : generator Q X ↔
      ∃ (x : ∀ i, Subtype (Q i)), (fun i => (x i).val) = X :=
  ObjectProperty.ofObj_iff (fun (x : ∀ i, Subtype (Q i)) => fun i => (x i).val) X

instance smallGenerator {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (Q : ∀ i, ObjectProperty (C i)) [Small.{w} I]
    [∀ i, ObjectProperty.Small.{w} (Q i)] : ObjectProperty.Small.{w} (generator Q) := by
  dsimp [generator]
  infer_instance

end Pi

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- A family in a product category is presentable if all of its components are presentable. -/
theorem isCardinalPresentable_pi_of_forall {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, HasCardinalFilteredColimits (C i) κ] (X : ∀ i, C i)
    (hX : ∀ i, IsCardinalPresentable (X i) κ) : IsCardinalPresentable X κ := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  have : ∀ i, HasColimitsOfShape J (C i) := fun i =>
    HasCardinalFilteredColimits.hasColimitsOfShape (C i) κ J
  have hci (i) := Pi.isColimitComponentCocone c hc i
  constructor
  · intro g
    have hfactor (i : I) : ∃ (j : J) (f : X i ⟶ (F ⋙ Pi.eval C i).obj j),
        f ≫ (Pi.componentCocone c i).ι.app j = g i := by
      have := hX i
      exact IsCardinalPresentable.exists_hom_of_isColimit κ (hci i) (g i)
    choose j f hf using hfactor
    let k := IsCardinalFiltered.max j hI
    refine ⟨k, fun i => f i ≫ F.map (IsCardinalFiltered.toMax j hI i) i, ?_⟩
    ext i
    simp only [Pi.comp_apply]
    dsimp only [k]
    rw [Category.assoc]
    have hc' : F.map (IsCardinalFiltered.toMax j hI i) i ≫
        c.ι.app (IsCardinalFiltered.max j hI) i = c.ι.app (j i) i := by
      simpa only [Pi.comp_apply] using congr($(c.w (IsCardinalFiltered.toMax j hI i)) i)
    rw [hc']
    exact hf i
  · intro j f₁ f₂ h
    have heq (i : I) : ∃ (k : J) (a : j ⟶ k),
        f₁ i ≫ (F ⋙ Pi.eval C i).map a = f₂ i ≫ (F ⋙ Pi.eval C i).map a := by
      have := hX i
      exact IsCardinalPresentable.exists_eq_of_isColimit' κ (hci i) (f₁ i) (f₂ i)
        congr($(h) i)
    choose k a hk using heq
    obtain ⟨l, b, d, hb⟩ := IsCardinalFiltered.wideSpan a hI
    refine ⟨l, d, ?_⟩
    ext i
    have hk' := congrArg (fun q => q ≫ F.map (b i) i) (hk i)
    simpa only [← hb i, Functor.map_comp, Functor.comp_map, Pi.eval_map,
      Category.assoc, Pi.comp_apply] using hk'


/-- The product of small component generators is itself a small filtered generator. -/
theorem isCardinalFilteredGenerator_piGenerator {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, HasCardinalFilteredColimits (C i) κ] {Q : ∀ i, ObjectProperty (C i)}
    (hQ : ∀ i, (Q i).IsCardinalFilteredGenerator κ) :
    (Pi.generator Q).IsCardinalFilteredGenerator κ := by
  refine .mk' (fun X hX => ?_) (fun X => ?_)
  · obtain ⟨x, rfl⟩ := (Pi.mem_generator_iff X).mp hX
    exact isCardinalPresentable_pi_of_forall hI _ (fun i =>
      (hQ i).le_isCardinalPresentable _ (x i).property)
  · have h (i) := (hQ i).exists_colimitsOfShape (X i)
    choose J _ hJ ps using h
    let p (i) := (ps i).some
    have : ∀ i, IsFiltered (J i) := fun i => isFiltered_of_isCardinalFiltered (J i) κ
    let q (i) := (p i).reindex (Pi.eval J i)
    have : Small.{w} I := hI.small
    have : Small.{w} (∀ i, J i) := inferInstance
    have : LocallySmall.{w} (∀ i, J i) :=
      ⟨fun A B => small_Pi (fun i => A i ⟶ B i)⟩
    refine ⟨∀ i, J i, inferInstance, essentiallySmall_of_small_of_locallySmall _,
      inferInstance, ⟨{
        diag := Functor.pi (fun i => (p i).diag)
        ι := (Pi.coconeOfComponents (F := Functor.pi (fun i => (p i).diag))
          (fun i => (q i).cocone)).ι
        isColimit := Pi.isColimitCoconeOfComponents
          (F := Functor.pi (fun i => (p i).diag)) (fun i => (q i).isColimit)
        prop_diag_obj := fun j => (Pi.mem_generator_iff _).mpr
          ⟨fun i => ⟨(p i).diag.obj (j i), (p i).prop_diag_obj (j i)⟩, rfl⟩ }⟩⟩


/-- Componentwise presentable objects form a filtered generator in a small product of
accessible categories. -/
theorem isCardinalFilteredGenerator_isCardinalPresentable_pi {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] :
    (show ObjectProperty (∀ i, C i) from
      fun X => ∀ i, IsCardinalPresentable (X i) κ).IsCardinalFilteredGenerator κ := by
  choose Q _ hQ using fun i => HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  refine (isCardinalFilteredGenerator_piGenerator hI hQ).of_le_isoClosure
    (fun X hX => ?_) (fun X hX => ?_)
  · apply ObjectProperty.le_isoClosure
    obtain ⟨x, rfl⟩ := (Pi.mem_generator_iff X).mp hX
    exact fun i => (hQ i).le_isCardinalPresentable _ (x i).property
  · exact isCardinalPresentable_pi_of_forall hI X hX

/-- A family in a small product of accessible categories is presentable exactly when every
component is presentable. -/
theorem isCardinalPresentable_pi_iff {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] (X : ∀ i, C i) :
    IsCardinalPresentable X κ ↔ ∀ i, IsCardinalPresentable (X i) κ := by
  let P : ObjectProperty (∀ i, C i) := fun X => ∀ i, IsCardinalPresentable (X i) κ
  have hP : P.IsCardinalFilteredGenerator κ :=
    isCardinalFilteredGenerator_isCardinalPresentable_pi hI
  constructor
  · intro hX
    have hX' : isCardinalPresentable (∀ i, C i) κ X := hX
    rw [hP.isPresentable_eq_retractClosure] at hX'
    obtain ⟨Y, hY, ⟨r⟩⟩ := hX'
    exact fun i => (isCardinalPresentable (C i) κ).prop_of_retract
      (r.map (Pi.eval C i)) (hY i)
  · exact isCardinalPresentable_pi_of_forall hI X

/-- A fewer-than-`κ` product of `κ`-accessible categories is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_pi {I : Type t} {C : I → Type u}
    [∀ i, Category.{v} (C i)] (hI : HasCardinalLT I κ)
    [∀ i, IsCardinalAccessibleCategory (C i) κ] :
    IsCardinalAccessibleCategory (∀ i, C i) κ := by
  choose Q _ hQ using fun i => HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  have : Small.{w} I := hI.small
  have : LocallySmall.{w} (∀ i, C i) := ⟨fun X Y => small_Pi (fun i => X i ⟶ Y i)⟩
  have : HasCardinalFilteredColimits (∀ i, C i) κ := {
    hasColimitsOfShape' := by
      intro J _ _
      have : ∀ i, HasColimitsOfShape J (C i) := fun i =>
        HasCardinalFilteredColimits.hasColimitsOfShape (C i) κ J
      exact ⟨fun F => Pi.hasColimitOfHasColimitCompEval⟩ }
  exact { exists_generator :=
    ⟨Pi.generator Q, inferInstance, isCardinalFilteredGenerator_piGenerator hI hQ⟩ }


namespace TypeExamples

attribute [local instance] TauCeti.fact_isRegular_aleph_one

/-- A countably infinite `ℵ₁`-small product checks both accessibility and presentability. -/
example (X : ℕ → Type w) :
    IsCardinalAccessibleCategory (ℕ → Type w) (Cardinal.aleph.{w} 1) ∧
      (IsCardinalPresentable X (Cardinal.aleph.{w} 1) ↔
        ∀ n, HasCardinalLT (X n) (Cardinal.aleph.{w} 1)) := by
  have hI : HasCardinalLT ℕ (Cardinal.aleph.{w} 1) :=
    (TauCeti.hasCardinalLT_aleph_one_iff ℕ).mpr inferInstance
  refine ⟨isCardinalAccessibleCategory_pi hI, ?_⟩
  simpa only [Types.isCardinalPresentable_iff] using (isCardinalPresentable_pi_iff hI X)

end TypeExamples

namespace AlephZeroCounterexample

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The filtered diagram of finite-support subfamilies of the constant singleton family. -/
@[expose, implicit_reducible] def finiteSupportDiagram :
    HasCardinalLT.Set ℕ Cardinal.aleph0.{0} ⥤ (ℕ → Type) where
  obj A n := { _x : PUnit.{1} // n ∈ A.val }
  map {A B} f := by
    -- A product morphism is the dependent family of its component morphisms.
    change ∀ n, { _x : PUnit.{1} // n ∈ A.val } ⟶ { _x : PUnit.{1} // n ∈ B.val }
    exact fun n => TypeCat.ofHom (fun x => ⟨x.val, f.le x.property⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma finiteSupportDiagram_obj (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}) (n : ℕ) :
    finiteSupportDiagram.obj A n = { _x : PUnit.{1} // n ∈ A.val } := rfl

@[simp] lemma finiteSupportDiagram_map {A B : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}}
    (f : A ⟶ B) (n : ℕ) (x : finiteSupportDiagram.obj A n) :
    finiteSupportDiagram.map f n x = ⟨x.val, f.le x.property⟩ := rfl

/-- The cocone on finite-support subfamilies with point the constant singleton family. -/
@[expose, implicit_reducible] def finiteSupportCocone : Cocone finiteSupportDiagram where
  pt _ := PUnit.{1}
  ι :=
    { app := by
        intro A
        -- Each leg is the family of the unique maps to the singleton type.
        change ∀ n, { _x : PUnit.{1} // n ∈ A.val } ⟶ PUnit.{1}
        exact fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
      naturality := by
        intro A B f
        ext n x
        rfl }

@[simp] lemma finiteSupportCocone_pt (n : ℕ) : finiteSupportCocone.pt n = PUnit := rfl

@[simp] lemma finiteSupportCocone_ι_app (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0})
    (n : ℕ) (x : finiteSupportDiagram.obj A n) :
    finiteSupportCocone.ι.app A n x = PUnit.unit := rfl

/-- The finite-support subfamilies have the constant singleton family as their filtered colimit. -/
noncomputable def isColimitFiniteSupportCocone : IsColimit finiteSupportCocone := by
  refine (Pi.isColimitCoconeOfComponents
    (c := Pi.componentCocone finiteSupportCocone) ?_).ofIsoColimit ?_
  · intro n
    refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun A x y _ => ?_)
    · let A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0} := ⟨{n}, by
        rw [hasCardinalLT_aleph0_iff]
        exact Set.finite_coe_iff.mpr (Set.finite_singleton n)⟩
      exact ⟨A, ⟨PUnit.unit, by simp [A]⟩, by cases x; rfl⟩
    · exact ⟨A, 𝟙 _, by cases x; cases y; rfl⟩
  · exact Cocone.ext (Iso.refl _) (fun A => by ext n x; rfl)

/-- At every finite stage there is a coordinate outside the support. -/
lemma exists_not_mem (A : HasCardinalLT.Set ℕ Cardinal.aleph0.{0}) :
    ∃ n : ℕ, n ∉ A.val := by
  have hA : A.val.Finite := Set.finite_coe_iff.mp
    ((hasCardinalLT_aleph0_iff A.val).mp A.property)
  exact hA.exists_notMem

/-- The family of singleton types in a countably infinite product of copies of `Type` is not
finitely presentable, although every component is finitely presentable. -/
theorem components_presentable_but_product_not :
    (∀ _ : ℕ, IsCardinalPresentable (PUnit.{1}) Cardinal.aleph0.{0}) ∧
      ¬ IsCardinalPresentable (fun _ : ℕ => PUnit.{1}) Cardinal.aleph0.{0} := by
  constructor
  · intro n
    rw [Types.isCardinalPresentable_iff]
    exact (hasCardinalLT_aleph0_iff _).mpr inferInstance
  · intro h
    have : IsCardinalPresentable finiteSupportCocone.pt Cardinal.aleph0.{0} := h
    obtain ⟨A, f, _⟩ := IsCardinalPresentable.exists_hom_of_isColimit
      Cardinal.aleph0.{0} isColimitFiniteSupportCocone (𝟙 _)
    obtain ⟨n, hn⟩ := exists_not_mem A
    exact hn (f n PUnit.unit).property

end AlephZeroCounterexample

end CategoryTheory


-- Signature and axiom audit, separate from the deliverable source.
#check @CategoryTheory.Pi.componentCocone
#print axioms CategoryTheory.Pi.componentCocone
#check @CategoryTheory.Pi.componentCocone_pt
#print axioms CategoryTheory.Pi.componentCocone_pt
#check @CategoryTheory.Pi.componentCocone_ι_app
#print axioms CategoryTheory.Pi.componentCocone_ι_app
#check @CategoryTheory.Pi.coconeOfComponents
#print axioms CategoryTheory.Pi.coconeOfComponents
#check @CategoryTheory.Pi.coconeOfComponents_pt
#print axioms CategoryTheory.Pi.coconeOfComponents_pt
#check @CategoryTheory.Pi.coconeOfComponents_ι_app
#print axioms CategoryTheory.Pi.coconeOfComponents_ι_app
#check @CategoryTheory.Pi.isColimitCoconeOfComponents
#print axioms CategoryTheory.Pi.isColimitCoconeOfComponents
#check @CategoryTheory.Pi.isColimitComponentCocone
#print axioms CategoryTheory.Pi.isColimitComponentCocone
#check @CategoryTheory.Pi.hasColimitOfHasColimitCompEval
#print axioms CategoryTheory.Pi.hasColimitOfHasColimitCompEval
#check @CategoryTheory.Pi.generator
#print axioms CategoryTheory.Pi.generator
#check @CategoryTheory.Pi.mem_generator_iff
#print axioms CategoryTheory.Pi.mem_generator_iff
#check @CategoryTheory.Pi.smallGenerator
#print axioms CategoryTheory.Pi.smallGenerator
#check @CategoryTheory.isCardinalPresentable_pi_of_forall
#print axioms CategoryTheory.isCardinalPresentable_pi_of_forall
#check @CategoryTheory.isCardinalFilteredGenerator_piGenerator
#print axioms CategoryTheory.isCardinalFilteredGenerator_piGenerator
#check @CategoryTheory.isCardinalFilteredGenerator_isCardinalPresentable_pi
#print axioms CategoryTheory.isCardinalFilteredGenerator_isCardinalPresentable_pi
#check @CategoryTheory.isCardinalPresentable_pi_iff
#print axioms CategoryTheory.isCardinalPresentable_pi_iff
#check @CategoryTheory.isCardinalAccessibleCategory_pi
#print axioms CategoryTheory.isCardinalAccessibleCategory_pi
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram_obj
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram_obj
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram_map
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportDiagram_map
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportCocone
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportCocone
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportCocone_pt
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportCocone_pt
#check @CategoryTheory.AlephZeroCounterexample.finiteSupportCocone_ι_app
#print axioms CategoryTheory.AlephZeroCounterexample.finiteSupportCocone_ι_app
#check @CategoryTheory.AlephZeroCounterexample.isColimitFiniteSupportCocone
#print axioms CategoryTheory.AlephZeroCounterexample.isColimitFiniteSupportCocone
#check @CategoryTheory.AlephZeroCounterexample.exists_not_mem
#print axioms CategoryTheory.AlephZeroCounterexample.exists_not_mem
#check @CategoryTheory.AlephZeroCounterexample.components_presentable_but_product_not
#print axioms CategoryTheory.AlephZeroCounterexample.components_presentable_but_product_not
