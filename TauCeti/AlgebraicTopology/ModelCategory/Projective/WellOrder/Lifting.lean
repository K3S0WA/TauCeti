/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Latching
public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
public import Mathlib.CategoryTheory.SmallObject.Iteration.Basic

/-!
# Transfinite lifting for well-ordered diagrams
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J]

/-- The restriction of a diagram to an initial closed interval. -/
abbrev diagramIic (X : J ⥤ C) (t : J) : Set.Iic t ⥤ C :=
  (Set.initialSegIic t).monotone.functor ⋙ X

/-- Glue natural transformations on all strict lower intervals and a new top component. -/
noncomputable def glueNatTrans {Y E : J ⥤ C} (t : J)
    (prev : ∀ (s : J), s < t → (diagramIic Y s ⟶ diagramIic E s))
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor (prev s hs) =
        prev r (h.trans_lt hs))
    (top : Y.obj t ⟶ E.obj t)
    (top_fac : ∀ (s : J) (hs : s < t), Y.map (homOfLE hs.le) ≫ top =
      (prev s hs).app ⟨s, le_rfl⟩ ≫ E.map (homOfLE hs.le)) :
    diagramIic Y t ⟶ diagramIic E t where
  app s :=
    if h : s.val < t then (prev s.val h).app ⟨s.val, le_rfl⟩
    else
      have hs : s.val = t := le_antisymm s.property (not_lt.mp h)
      eqToHom (congrArg Y.obj hs) ≫ top ≫ eqToHom (congrArg E.obj hs.symm)
  naturality {s₁ s₂} f := by
    rcases s₁ with ⟨s₁, h₁le⟩
    rcases s₂ with ⟨s₂, h₂le⟩
    by_cases h₂ : s₂ < t
    · have h₁ : s₁ < t := (show s₁ ≤ s₂ from f.le).trans_lt h₂
      simp only [dite_eq_left, h₂, h₁]
      rw [← compat (show s₁ ≤ s₂ from f.le) h₂]
      exact (prev s₂ h₂).naturality
        (homOfLE f.le : (⟨s₁, f.le⟩ : Set.Iic s₂) ⟶ ⟨s₂, le_rfl⟩)
    · have hs₂ : s₂ = t := le_antisymm h₂le (not_lt.mp h₂)
      subst s₂
      by_cases h₁ : s₁ < t
      · simp only [dite_eq_left, h₁, lt_irrefl, eqToHom_refl, Category.comp_id,
          Category.id_comp]
        exact top_fac s₁ h₁
      · obtain rfl : s₁ = t := le_antisymm (show s₁ ≤ t from f.le) (not_lt.mp h₁)
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        rw [hf]
        simp

@[simp]
lemma glueNatTrans_app_of_lt {Y E : J ⥤ C} (t : J)
    (prev : ∀ (s : J), s < t → (diagramIic Y s ⟶ diagramIic E s))
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor (prev s hs) =
        prev r (h.trans_lt hs))
    (top : Y.obj t ⟶ E.obj t)
    (top_fac : ∀ (s : J) (hs : s < t), Y.map (homOfLE hs.le) ≫ top =
      (prev s hs).app ⟨s, le_rfl⟩ ≫ E.map (homOfLE hs.le))
    (s : J) (hs : s < t) :
    (glueNatTrans t prev compat top top_fac).app ⟨s, hs.le⟩ =
      (prev s hs).app ⟨s, le_rfl⟩ := by
  simp [glueNatTrans, hs]

@[simp]
lemma glueNatTrans_app_top {Y E : J ⥤ C} (t : J)
    (prev : ∀ (s : J), s < t → (diagramIic Y s ⟶ diagramIic E s))
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor (prev s hs) =
        prev r (h.trans_lt hs))
    (top : Y.obj t ⟶ E.obj t)
    (top_fac : ∀ (s : J) (hs : s < t), Y.map (homOfLE hs.le) ≫ top =
      (prev s hs).app ⟨s, le_rfl⟩ ≫ E.map (homOfLE hs.le)) :
    (glueNatTrans t prev compat top top_fac).app ⟨t, le_rfl⟩ = top := by
  simp [glueNatTrans]

/-- A natural lift on an initial closed interval of a square of diagrams. -/
structure PartialLift {X Y E B : J ⥤ C} (φ : X ⟶ Y) (π : E ⟶ B)
    (a : X ⟶ E) (b : Y ⟶ B) (t : J) where
  /-- The underlying natural transformation. -/
  l : diagramIic Y t ⟶ diagramIic E t
  /-- The left factorization equation at each component. -/
  left (s : Set.Iic t) : φ.app s.val ≫ l.app s = a.app s.val
  /-- The right factorization equation at each component. -/
  right (s : Set.Iic t) : l.app s ≫ π.app s.val = b.app s.val

namespace PartialLift

variable {X Y E B : J ⥤ C} {φ : X ⟶ Y} {π : E ⟶ B} {a : X ⟶ E} {b : Y ⟶ B}

@[ext]
lemma ext {t : J} {P Q : PartialLift φ π a b t} (h : P.l = Q.l) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Restrict a partial lift to a smaller closed interval. -/
def trunc {t : J} (P : PartialLift φ π a b t) {s : J} (h : s ≤ t) :
    PartialLift φ π a b s where
  l := Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor P.l
  left r := P.left ⟨r.val, r.property.trans h⟩
  right r := P.right ⟨r.val, r.property.trans h⟩

@[simp]
lemma trunc_l {t : J} (P : PartialLift φ π a b t) {s : J} (h : s ≤ t) :
    (P.trunc h).l = Functor.whiskerLeft
      (Set.initialSegIicIicOfLE h).monotone.functor P.l := rfl

/-- The inverse system of partial lifts. -/
def functor (φ : X ⟶ Y) (π : E ⟶ B) (a : X ⟶ E) (b : Y ⟶ B) : Jᵒᵖ ⥤ Type _ where
  obj t := PartialLift φ π a b t.unop
  map {t₁ t₂} f := ↾fun P ↦ P.trunc (leOfHom f.unop)
  map_id t := by
    ext P
    rfl
  map_comp {t₁ t₂ t₃} f g := by
    ext P
    rfl

/-- The cocone formed by all earlier partial lifts. -/
noncomputable abbrev previousCocone (t : J)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) : Cocone (diagramPrefix Y t) where
  pt := E.obj t
  ι :=
    { app := fun s ↦ (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ ≫
        E.map (homOfLE s.property.le)
      naturality := by
        intro r s f
        dsimp
        rw [← compat (show r.val ≤ s.val from f.le) s.property]
        simp only [trunc_l, Functor.whiskerLeft_app, Category.comp_id]
        have hnat := (prev s.val s.property).l.naturality
          (homOfLE f.le : (⟨r.val, f.le⟩ : Set.Iic s.val) ⟶ ⟨s.val, le_rfl⟩)
        have h : r.val ≤ s.val := f.le
        let f' : (⟨r.val, h⟩ : Set.Iic s.val) ⟶ ⟨s.val, le_rfl⟩ := homOfLE h
        have hmap : (Set.principalSegIio t).monotone.functor.map f =
            (Set.initialSegIic s.val).monotone.functor.map f' :=
          Subsingleton.elim _ _
        rw [hmap, reassoc_of% hnat, ← E.map_comp]
        have hcomp : (Set.initialSegIic s.val).monotone.functor.map f' ≫
            homOfLE s.property.le = homOfLE (h.trans s.property.le) :=
          Subsingleton.elim _ _
        rw [hcomp]
        rfl }

@[simp]
lemma previousCocone_ι_app (t : J)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) (s : Set.Iio t) :
    (previousCocone t prev compat).ι.app s =
      (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ ≫
        E.map (homOfLE s.property.le) := by
  dsimp [previousCocone]

/-- The map from a target latching object induced by all earlier lifts. -/
noncomputable abbrev previousMap (d : Latching Y t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) : d.cocone.pt ⟶ E.obj t :=
  d.isColimit.desc (previousCocone t prev compat)

@[reassoc]
lemma previousMap_ι (d : Latching Y t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) (s : Set.Iio t) :
    d.cocone.ι.app s ≫ previousMap d prev compat =
      (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ ≫
        E.map (homOfLE s.property.le) := by
  apply d.isColimit.fac

lemma previousMap_comp_π (d : Latching Y t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) :
    previousMap d prev compat ≫ π.app t = d.map ≫ b.app t := by
  apply d.isColimit.hom_ext
  intro s
  rw [previousMap_ι_assoc, π.naturality]
  change (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ ≫
    π.app s.val ≫ B.map (homOfLE s.property.le) = d.cocone.ι.app s ≫ d.map ≫ b.app t
  have hright : (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ ≫
      π.app s.val = b.app s.val := (prev s.val s.property).right ⟨s.val, le_rfl⟩
  rw [reassoc_of% hright, reassoc_of% d.fac s, b.naturality]

lemma pushout_condition (d : RelativeLatchingData φ t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) :
    d.source.map ≫ a.app t = d.map ≫ previousMap d.target prev compat := by
  apply d.source.isColimit.hom_ext
  intro s
  have hleft : φ.app s.val ≫ (prev s.val s.property).l.app ⟨s.val, le_rfl⟩ =
      a.app s.val := (prev s.val s.property).left ⟨s.val, le_rfl⟩
  rw [reassoc_of% d.source.fac s, a.naturality, reassoc_of% d.map_ι s,
    previousMap_ι, reassoc_of% hleft]

/-- The top map on the relative latching pushout. -/
noncomputable abbrev topMap (d : RelativeLatchingData φ t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) : d.P ⟶ E.obj t :=
  d.isPushout.desc (a.app t) (previousMap d.target prev compat)
    (pushout_condition d prev compat)

@[reassoc]
lemma topMap_inl (d : RelativeLatchingData φ t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) :
    d.inl ≫ topMap d prev compat = a.app t := by
  apply d.isPushout.inl_desc

@[reassoc]
lemma topMap_inr (d : RelativeLatchingData φ t)
    (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) :
    d.inr ≫ topMap d prev compat = previousMap d.target prev compat := by
  apply d.isPushout.inr_desc

/-- The data supplied by one lifting step. -/
structure LiftStep (t : J) (prev : ∀ (s : J), s < t → PartialLift φ π a b s) where
  /-- The new top component. -/
  top : Y.obj t ⟶ E.obj t
  /-- The left equation at the new component. -/
  left : φ.app t ≫ top = a.app t
  /-- The right equation at the new component. -/
  right : top ≫ π.app t = b.app t
  /-- Compatibility with all earlier components. -/
  top_fac (s : J) (hs : s < t) : Y.map (homOfLE hs.le) ≫ top =
    (prev s hs).l.app ⟨s, le_rfl⟩ ≫ E.map (homOfLE hs.le)

/-- Construct one lifting step from a compatible family of earlier lifts. -/
noncomputable def extendStep (I K : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b)
    (t : J) (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) : LiftStep t prev := by
  let d := (hφ t).choose
  have hd := (hφ t).choose_spec
  let top := topMap d prev compat
  have sqR : CommSq top d.corner (π.app t) (b.app t) := ⟨by
    apply d.isPushout.hom_ext
    · rw [← Category.assoc, topMap_inl, reassoc_of% d.inl_corner]
      exact congrArg (fun k ↦ k.app t) sq.w
    · rw [← Category.assoc, topMap_inr, reassoc_of% d.inr_corner,
        previousMap_comp_π]⟩
  have := hlift d.corner (π.app t) hd (hπ t)
  exact
    { top := sqR.lift
      left := by
        rw [← d.inl_corner, Category.assoc, sqR.fac_left, topMap_inl]
      right := sqR.fac_right
      top_fac := by
        intro s hs
        rw [← d.target.fac ⟨s, hs⟩, ← d.inr_corner]
        simp only [Category.assoc]
        rw [sqR.fac_left, topMap_inr, previousMap_ι] }

/-- Extend a compatible family of earlier lifts to the next closed interval. -/
noncomputable def extend (I K : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b)
    (t : J) (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs)) : PartialLift φ π a b t := by
  let step := extendStep I K hlift hφ hπ sq t prev compat
  have compat' : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor (prev s hs).l =
        (prev r (h.trans_lt hs)).l := by
    intro r s h hs
    simpa only [trunc_l] using congrArg (fun P ↦ P.l) (compat h hs)
  exact
    { l := glueNatTrans t (fun s hs ↦ (prev s hs).l) compat' step.top step.top_fac
      left := by
        rintro ⟨s, hst⟩
        by_cases hs : s < t
        · rw [show (⟨s, hst⟩ : Set.Iic t) = ⟨s, hs.le⟩ from Subtype.ext rfl]
          rw [glueNatTrans_app_of_lt]
          exact (prev s hs).left ⟨s, le_rfl⟩
        · have hst' : s = t := le_antisymm hst (not_lt.mp hs)
          subst s
          rw [show (⟨t, hst⟩ : Set.Iic t) = ⟨t, le_rfl⟩ from Subtype.ext rfl]
          rw [glueNatTrans_app_top]
          exact step.left
      right := by
        rintro ⟨s, hst⟩
        by_cases hs : s < t
        · rw [show (⟨s, hst⟩ : Set.Iic t) = ⟨s, hs.le⟩ from Subtype.ext rfl]
          rw [glueNatTrans_app_of_lt]
          exact (prev s hs).right ⟨s, le_rfl⟩
        · have hst' : s = t := le_antisymm hst (not_lt.mp hs)
          subst s
          rw [show (⟨t, hst⟩ : Set.Iic t) = ⟨t, le_rfl⟩ from Subtype.ext rfl]
          rw [glueNatTrans_app_top]
          exact step.right }

lemma extend_trunc (I K : MorphismProperty C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b)
    (t : J) (prev : ∀ (s : J), s < t → PartialLift φ π a b s)
    (compat : ∀ {r s : J} (h : r ≤ s) (hs : s < t),
      (prev s hs).trunc h = prev r (h.trans_lt hs))
    {r : J} (hr : r < t) :
    (extend I K hlift hφ hπ sq t prev compat).trunc hr.le = prev r hr := by
  apply ext
  apply NatTrans.ext
  apply funext
  intro s
  have hs : s.val < t := s.property.trans_lt hr
  have compat' : ∀ {u v : J} (h : u ≤ v) (hv : v < t),
      Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor (prev v hv).l =
        (prev u (h.trans_lt hv)).l := by
    intro u v h hv
    simpa only [trunc_l] using congrArg (fun P ↦ P.l) (compat h hv)
  change (glueNatTrans t (fun u hu ↦ (prev u hu).l) compat'
      (extendStep I K hlift hφ hπ sq t prev compat).top
      (extendStep I K hlift hφ hπ sq t prev compat).top_fac).app
    ⟨s.val, hs.le⟩ = (prev r hr).l.app s
  rw [glueNatTrans_app_of_lt (s := s.val) (hs := hs)]
  have hc := congrArg (fun P ↦ P.l.app ⟨s.val, le_rfl⟩) (compat s.property hr)
  simp only [trunc_l, Functor.whiskerLeft_app] at hc
  change (prev r hr).l.app s = (prev s.val hs).l.app ⟨s.val, le_rfl⟩ at hc
  exact hc.symm

/-- The transfinite induction data for partial lifts. -/
noncomputable def inductionData (I K : MorphismProperty C)
    [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b) :
    (PartialLift.functor φ π a b).WellOrderInductionData :=
  Functor.WellOrderInductionData.ofExists
    (fun j hj P ↦ by
      let prev : ∀ (s : J), s < Order.succ j → PartialLift φ π a b s :=
        fun s hs ↦ P.trunc ((Order.lt_succ_iff_of_not_isMax hj).1 hs)
      have compat : ∀ {r s : J} (h : r ≤ s) (hs : s < Order.succ j),
          (prev s hs).trunc h = prev r (h.trans_lt hs) := by
        intro r s h hs
        apply ext
        rfl
      refine ⟨extend I K hlift hφ hπ sq (Order.succ j) prev compat, ?_⟩
      have h := extend_trunc I K hlift hφ hπ sq (Order.succ j) prev compat
        (Order.lt_succ_of_not_isMax hj)
      change (extend I K hlift hφ hπ sq (Order.succ j) prev compat).trunc
        (Order.le_succ j) = P
      rw [h]
      apply ext
      rfl)
    (fun j _hj x ↦ by
      let prev : ∀ (s : J), s < j → PartialLift φ π a b s :=
        fun s hs ↦ x.val (Opposite.op ⟨s, hs⟩)
      have compat : ∀ {r s : J} (h : r ≤ s) (hs : s < j),
          (prev s hs).trunc h = prev r (h.trans_lt hs) := by
        intro r s h hs
        exact x.property (homOfLE h : (⟨r, h.trans_lt hs⟩ : Set.Iio j) ⟶ ⟨s, hs⟩).op
      refine ⟨extend I K hlift hφ hπ sq j prev compat, fun i hi ↦ ?_⟩
      change (extend I K hlift hφ hπ sq j prev compat).trunc hi.le =
        x.val (Opposite.op ⟨i, hi⟩)
      exact extend_trunc I K hlift hφ hπ sq j prev compat hi)

/-- A partial lift at the bottom of the well-order. -/
noncomputable def bottom (I K : MorphismProperty C) [OrderBot J] [SuccOrder J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b) :
    PartialLift φ π a b ⊥ :=
  extend I K hlift hφ hπ sq ⊥
    (fun _s hs ↦ (not_lt_bot hs).elim) (fun _s hs ↦ (not_lt_bot hs).elim)

/-- A compatible family of partial lifts over the whole well-order. -/
noncomputable def sections (I K : MorphismProperty C)
    [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b) :
    (PartialLift.functor φ π a b).sections :=
  (inductionData I K hlift hφ hπ sq).sectionsMk (bottom I K hlift hφ hπ sq)

/-- The global natural transformation obtained from the compatible partial lifts. -/
noncomputable def globalNatTrans (I K : MorphismProperty C)
    [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) (sq : CommSq a φ π b) : Y ⟶ E where
  app t := (sections I K hlift hφ hπ sq).val (Opposite.op t) |>.l.app ⟨t, le_rfl⟩
  naturality {t₁ t₂} f := by
    let s := sections I K hlift hφ hπ sq
    have hs := congrArg (fun P ↦ P.l.app ⟨t₁, le_rfl⟩) (s.property f.op)
    change Y.map f ≫ (s.val (Opposite.op t₂)).l.app ⟨t₂, le_rfl⟩ =
      (s.val (Opposite.op t₁)).l.app ⟨t₁, le_rfl⟩ ≫ E.map f
    rw [← hs]
    exact (s.val (Opposite.op t₂)).l.naturality
      (homOfLE f.le : (⟨t₁, f.le⟩ : Set.Iic t₂) ⟶ ⟨t₂, le_rfl⟩)

/-- A relative map lifts against any levelwise map to which the local lifting hypothesis applies. -/
theorem hasLift_of_relative (I K : MorphismProperty C)
    [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) {a : X ⟶ E} {b : Y ⟶ B}
    (sq : CommSq a φ π b) : sq.HasLift :=
  CommSq.HasLift.mk'
    { l := globalNatTrans I K hlift hφ hπ sq
      fac_left := by
        ext t
        exact (sections I K hlift hφ hπ sq).val (Opposite.op t) |>.left ⟨t, le_rfl⟩
      fac_right := by
        ext t
        exact (sections I K hlift hφ hπ sq).val (Opposite.op t) |>.right ⟨t, le_rfl⟩ }

/-- Relative latching conditions give the left lifting property against levelwise maps. -/
theorem hasLiftingProperty_of_relative (I K : MorphismProperty C)
    [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      I i → K p → HasLiftingProperty i p)
    (hφ : Relative I φ) (hπ : ∀ t, K (π.app t)) : HasLiftingProperty φ π where
  sq_hasLift {_a _b} sq := hasLift_of_relative I K hlift hφ hπ sq

end PartialLift

end HomotopicalAlgebra.Projective.WellOrder
