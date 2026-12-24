/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Lifting

/-!
# Lifting properties of latching comparison maps
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J]

/-- View an element below `k` in the ambient order as an element below `k` in `Set.Iio t`. -/
abbrev prefixElement {t : J} (k : Set.Iio t) (s : Set.Iio k.val) : Set.Iio k :=
  ⟨⟨s.val, s.property.trans k.property⟩, s.property⟩

/-- A single component of a lift into a constant target. -/
structure ConstantLiftAt {X Y : J ⥤ C} (φ : X ⟶ Y) {t : J}
    {A B : C} (q : A ⟶ B) (α : diagramPrefix X t ⟶ (Functor.const _).obj A)
    (β : diagramPrefix Y t ⟶ (Functor.const _).obj B) (k : Set.Iio t) where
  /-- The lifting morphism. -/
  l : Y.obj k.val ⟶ A
  /-- The left equation. -/
  left : φ.app k.val ≫ l = α.app k
  /-- The right equation. -/
  right : l ≫ q = β.app k

namespace ConstantLiftAt

variable {X Y : J ⥤ C} {φ : X ⟶ Y} {t : J} {A B : C}
  {α : diagramPrefix X t ⟶ (Functor.const _).obj A}
  {β : diagramPrefix Y t ⟶ (Functor.const _).obj B}

@[ext]
lemma ext {k : Set.Iio t} {P Q : ConstantLiftAt φ q α β k} (h : P.l = Q.l) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Restrict a component along the order. -/
def trunc {k₂ : Set.Iio t} (P : ConstantLiftAt φ q α β k₂)
    {k₁ : Set.Iio t} (h : k₁ ≤ k₂) : ConstantLiftAt φ q α β k₁ where
  l := Y.map (homOfLE (show k₁.val ≤ k₂.val from h)) ≫ P.l
  left := by
    rw [← Category.assoc, ← φ.naturality, Category.assoc, P.left]
    simpa using α.naturality (homOfLE h : k₁ ⟶ k₂)
  right := by
    rw [Category.assoc, P.right]
    simpa using β.naturality (homOfLE h : k₁ ⟶ k₂)

/-- The inverse system of constant-target lifting components. -/
def functor (φ : X ⟶ Y) (q : A ⟶ B) (α : diagramPrefix X t ⟶ (Functor.const _).obj A)
    (β : diagramPrefix Y t ⟶ (Functor.const _).obj B) : (Set.Iio t)ᵒᵖ ⥤ Type _ where
  obj k := ConstantLiftAt φ q α β k.unop
  map {k₁ k₂} f := ↾fun P ↦ P.trunc f.unop.le
  map_id k := by
    ext P
    change Y.map (homOfLE (show k.unop.val ≤ k.unop.val from le_rfl)) ≫ P.l = P.l
    have hf : (homOfLE (show k.unop.val ≤ k.unop.val from le_rfl) :
        k.unop.val ⟶ k.unop.val) = 𝟙 _ := Subsingleton.elim _ _
    rw [hf]
    rw [Y.map_id, Category.id_comp]
  map_comp {k₁ k₂ k₃} f g := by
    ext P
    change Y.map (homOfLE (show k₃.unop.val ≤ k₁.unop.val from
        g.unop.le.trans f.unop.le)) ≫ P.l =
      Y.map (homOfLE (show k₃.unop.val ≤ k₂.unop.val from g.unop.le)) ≫
        Y.map (homOfLE (show k₂.unop.val ≤ k₁.unop.val from f.unop.le)) ≫ P.l
    have hf : (homOfLE (show k₃.unop.val ≤ k₁.unop.val from
        g.unop.le.trans f.unop.le) : k₃.unop.val ⟶ k₁.unop.val) =
        homOfLE (show k₃.unop.val ≤ k₂.unop.val from g.unop.le) ≫
          homOfLE (show k₂.unop.val ≤ k₁.unop.val from f.unop.le) :=
      Subsingleton.elim _ _
    rw [hf, Functor.map_comp, Category.assoc]


/-- The data constructed at one stage of the constant-target induction. -/
structure Step (k : Set.Iio t) (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val) where
  /-- The new lifting component. -/
  value : ConstantLiftAt φ q α β k
  /-- Compatibility with every earlier component. -/
  top_fac (s : Set.Iio k.val) : Y.map (homOfLE s.property.le) ≫ value.l =
    (prev (prefixElement k s)).l

/-- The cocone of earlier components into the constant target. -/
noncomputable abbrev previousCocone (k : Set.Iio t)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) : Cocone (diagramPrefix Y k.val) where
  pt := A
  ι :=
    { app := fun s ↦ (prev (prefixElement k s)).l
      naturality := by
        intro r s f
        dsimp
        have h : prefixElement k r ≤ prefixElement k s := f.le
        have hf : (Set.principalSegIio k.val).monotone.functor.map f =
            homOfLE (show r.val ≤ s.val from f.le) := Subsingleton.elim _ _
        rw [hf, compat h]
        simp }

/-- The map out of the target latching object. -/
noncomputable abbrev previousMap (k : Set.Iio t) (d : Latching Y k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) : d.cocone.pt ⟶ A :=
  d.isColimit.desc (previousCocone k prev compat)

@[reassoc]
lemma previousMap_ι (k : Set.Iio t) (d : Latching Y k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) (s : Set.Iio k.val) :
    d.cocone.ι.app s ≫ previousMap k d prev compat =
      (prev (prefixElement k s)).l := by
  apply d.isColimit.fac

lemma previousMap_comp_q (k : Set.Iio t) (d : Latching Y k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) :
    previousMap k d prev compat ≫ q = d.map ≫ β.app k := by
  apply d.isColimit.hom_ext
  intro s
  rw [previousMap_ι_assoc, (prev (prefixElement k s)).right,
    reassoc_of% d.fac s]
  simpa using (β.naturality (homOfLE s.property.le : (prefixElement k s).val ⟶ k)).symm

lemma pushout_condition (I : MorphismProperty C) (hφ : Relative I φ)
    (k : Set.Iio t) (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) :
    (hφ k.val).choose.source.map ≫ α.app k =
      (hφ k.val).choose.map ≫ previousMap k (hφ k.val).choose.target prev compat := by
  let d := (hφ k.val).choose
  apply d.source.isColimit.hom_ext
  intro s
  rw [reassoc_of% d.source.fac s]
  change (diagramPrefix X t).map (homOfLE s.property.le :
    (prefixElement k s).val ⟶ k) ≫ α.app k = _
  rw [(α.naturality (homOfLE s.property.le : (prefixElement k s).val ⟶ k)),
    reassoc_of% d.map_ι s, previousMap_ι, (prev (prefixElement k s)).left]
  simp

/-- The top map on the relative pushout for a constant-target lifting stage. -/
noncomputable abbrev topMap (k : Set.Iio t) (d : RelativeLatchingData φ k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) : d.P ⟶ A :=
  d.isPushout.desc (α.app k) (previousMap k d.target prev compat) (by
    apply d.source.isColimit.hom_ext
    intro s
    rw [reassoc_of% d.source.fac s]
    change (diagramPrefix X t).map (homOfLE s.property.le :
      (prefixElement k s).val ⟶ k) ≫ α.app k = _
    rw [(α.naturality (homOfLE s.property.le : (prefixElement k s).val ⟶ k)),
      reassoc_of% d.map_ι s, previousMap_ι, (prev (prefixElement k s)).left]
    simp)

@[reassoc]
lemma topMap_inl (k : Set.Iio t) (d : RelativeLatchingData φ k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) :
    d.inl ≫ topMap k d prev compat = α.app k := by
  apply d.isPushout.inl_desc

@[reassoc]
lemma topMap_inr (k : Set.Iio t) (d : RelativeLatchingData φ k.val)
    (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) :
    d.inr ≫ topMap k d prev compat = previousMap k d.target prev compat := by
  apply d.isPushout.inr_desc

/-- Construct one constant-target lifting stage. -/
noncomputable def extendStep (I : MorphismProperty C) (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k)
    (k : Set.Iio t) (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) : Step k prev := by
  let d := (hφ k.val).choose
  have hd := (hφ k.val).choose_spec
  let top := topMap k d prev compat
  have sqR : CommSq top d.corner q (β.app k) := ⟨by
    apply d.isPushout.hom_ext
    · rw [← Category.assoc, topMap_inl, reassoc_of% d.inl_corner]
      exact hsq k
    · rw [← Category.assoc, topMap_inr, reassoc_of% d.inr_corner,
        previousMap_comp_q]⟩
  have := hlift d.corner hd
  exact
    { value :=
        { l := sqR.lift
          left := by
            rw [← d.inl_corner, Category.assoc, sqR.fac_left, topMap_inl]
          right := sqR.fac_right }
      top_fac := by
        intro s
        rw [← d.target.fac s, ← d.inr_corner]
        simp only [Category.assoc]
        rw [sqR.fac_left, topMap_inr, previousMap_ι] }

lemma extendStep_trunc (I : MorphismProperty C) (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k)
    (k : Set.Iio t) (prev : ∀ r : Set.Iio k, ConstantLiftAt φ q α β r.val)
    (compat : ∀ {r s : Set.Iio k} (h : r ≤ s),
      Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
      (prev s).l = (prev r).l) (r : Set.Iio k) :
    (extendStep I hφ hlift hsq k prev compat).value.trunc r.property.le = prev r := by
  apply ext
  have h := (extendStep I hφ hlift hsq k prev compat).top_fac ⟨r.val.val, r.property⟩
  simpa [trunc, prefixElement] using h

/-- The transfinite induction data for constant-target lifts. -/
noncomputable def inductionData (I : MorphismProperty C) [OrderBot (Set.Iio t)]
    [SuccOrder (Set.Iio t)] [WellFoundedLT (Set.Iio t)] (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k) :
    (functor φ q α β).WellOrderInductionData :=
  Functor.WellOrderInductionData.ofExists
    (fun j hj P ↦ by
      let prev : ∀ r : Set.Iio (Order.succ j), ConstantLiftAt φ q α β r.val :=
        fun r ↦ P.trunc ((Order.lt_succ_iff_of_not_isMax hj).1 r.property)
      have compat : ∀ {r s : Set.Iio (Order.succ j)} (h : r ≤ s),
          Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
            (prev s).l = (prev r).l := by
        intro r s h
        have hf : (homOfLE (show r.val.val ≤ s.val.val from h) :
            r.val.val ⟶ s.val.val) ≫
            homOfLE (show s.val.val ≤ j.val from
              (Order.lt_succ_iff_of_not_isMax hj).1 s.property) =
            homOfLE (show r.val.val ≤ j.val from
              (Order.lt_succ_iff_of_not_isMax hj).1 r.property) :=
          Subsingleton.elim _ _
        dsimp [prev, trunc]
        rw [← Category.assoc, ← Y.map_comp, hf]
      refine ⟨(extendStep I hφ hlift hsq (Order.succ j) prev compat).value, ?_⟩
      have h := extendStep_trunc I hφ hlift hsq (Order.succ j) prev compat ⟨j, Order.lt_succ_of_not_isMax hj⟩
      change (extendStep I hφ hlift hsq (Order.succ j) prev compat).value.trunc
        (Order.le_succ j) = P
      rw [h]
      apply ext
      change Y.map (homOfLE (show j.val ≤ j.val from le_rfl)) ≫ P.l = P.l
      have hf : (homOfLE (show j.val ≤ j.val from le_rfl) : j.val ⟶ j.val) =
          𝟙 _ := Subsingleton.elim _ _
      rw [hf, Y.map_id, Category.id_comp])
    (fun j _hj x ↦ by
      let prev : ∀ r : Set.Iio j, ConstantLiftAt φ q α β r.val :=
        fun r ↦ x.val (Opposite.op r)
      have compat : ∀ {r s : Set.Iio j} (h : r ≤ s),
          Y.map (homOfLE (show r.val.val ≤ s.val.val from h)) ≫
            (prev s).l = (prev r).l := by
        intro r s h
        exact congrArg (fun P ↦ P.l) (x.property (homOfLE h : r ⟶ s).op)
      refine ⟨(extendStep I hφ hlift hsq j prev compat).value, fun i hi ↦ ?_⟩
      exact extendStep_trunc I hφ hlift hsq j prev compat ⟨i, hi⟩)

/-- A constant-target component at the bottom. -/
noncomputable def bottom (I : MorphismProperty C) [OrderBot (Set.Iio t)]
    [SuccOrder (Set.Iio t)] (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k) :
    ConstantLiftAt φ q α β ⊥ :=
  (extendStep I hφ hlift hsq ⊥
    (fun r ↦ (not_lt_of_ge
      (bot_le : (⊥ : Set.Iio t) ≤ r.val) r.property).elim)
    (fun {_r s} _h ↦ (not_lt_of_ge
      (bot_le : (⊥ : Set.Iio t) ≤ s.val) s.property).elim)).value

/-- A compatible family of constant-target components below `t`. -/
noncomputable def sections (I : MorphismProperty C) [OrderBot (Set.Iio t)]
    [SuccOrder (Set.Iio t)] [WellFoundedLT (Set.Iio t)] (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k) :
    (functor φ q α β).sections :=
  (inductionData I hφ hlift hsq).sectionsMk (bottom I hφ hlift hsq)

end ConstantLiftAt

/-- The natural transformation determined by the source cocone and a square. -/
def sourceNatTrans {X Y : J ⥤ C} {φ : X ⟶ Y} {t : J} {A : C}
    (d : RelativeLatchingData φ t) (a : d.source.cocone.pt ⟶ A) :
    diagramPrefix X t ⟶ (Functor.const _).obj A where
  app s := d.source.cocone.ι.app s ≫ a
  naturality := by
    intro r s f
    simpa using congrArg (fun k ↦ k ≫ a) (d.source.cocone.w f)

/-- The natural transformation determined by the target cocone and a square. -/
def targetNatTrans {X Y : J ⥤ C} {φ : X ⟶ Y} {t : J} {B : C}
    (d : RelativeLatchingData φ t) (b : d.target.cocone.pt ⟶ B) :
    diagramPrefix Y t ⟶ (Functor.const _).obj B where
  app s := d.target.cocone.ι.app s ≫ b
  naturality := by
    intro r s f
    simpa using congrArg (fun k ↦ k ≫ b) (d.target.cocone.w f)

/-- Lift a square against a latching comparison map when the strict prefix has a bottom. -/
theorem hasLift_of_not_isMin [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : J ⥤ C} {φ : X ⟶ Y} {t : J} {A B : C} (q : A ⟶ B)
    (I : MorphismProperty C) (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (d : RelativeLatchingData φ t) (a : d.source.cocone.pt ⟶ A)
    (b : d.target.cocone.pt ⟶ B) (sq : CommSq a d.map q b) (ht : ¬IsMin t) :
    sq.HasLift := by
  have hbot : (⊥ : J) < t := Ne.bot_lt' (by
    rintro rfl
    exact ht isMin_bot)
  let _ : OrderBot (Set.Iio t) :=
    { bot := ⟨⊥, hbot⟩
      bot_le := by
        intro s
        exact bot_le }
  let α := sourceNatTrans d a
  let β := targetNatTrans d b
  have hsq : ∀ k : Set.Iio t, α.app k ≫ q = φ.app k.val ≫ β.app k := by
    intro k
    dsimp [α, β, sourceNatTrans, targetNatTrans]
    rw [Category.assoc, sq.w, reassoc_of% d.map_ι k]
  let s := ConstantLiftAt.sections I hφ hlift hsq
  let c : Cocone (diagramPrefix Y t) := Cocone.mk A
    { app := fun k ↦ (s.val (Opposite.op k)).l
      naturality := by
        intro k₁ k₂ f
        dsimp
        have h := congrArg (fun P ↦ P.l) (s.property f.op)
        change Y.map (homOfLE (show k₁.val ≤ k₂.val from f.le)) ≫
          (s.val (Opposite.op k₂)).l = (s.val (Opposite.op k₁)).l at h
        rw [Category.comp_id]
        change Y.map (homOfLE (show k₁.val ≤ k₂.val from f.le)) ≫
          (s.val (Opposite.op k₂)).l = (s.val (Opposite.op k₁)).l
        exact h }
  exact CommSq.HasLift.mk'
    { l := d.target.isColimit.desc c
      fac_left := by
        apply d.source.isColimit.hom_ext
        intro k
        rw [reassoc_of% d.map_ι k, d.target.isColimit.fac,
          (s.val (Opposite.op k)).left]
        rfl
      fac_right := by
        apply d.target.isColimit.hom_ext
        intro k
        rw [d.target.isColimit.fac_assoc, (s.val (Opposite.op k)).right]
        rfl }

/-- Relative latching conditions imply the lifting property of every latching comparison map. -/
theorem hasLiftingProperty_latchingMap [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : J ⥤ C} {φ : X ⟶ Y} {t : J} {A B : C} (q : A ⟶ B)
    (I : MorphismProperty C) (hφ : Relative I φ)
    (hlift : ∀ {A B : C} (i : A ⟶ B), I i → HasLiftingProperty i q)
    (d : RelativeLatchingData φ t) : HasLiftingProperty d.map q where
  sq_hasLift {a b} sq := by
    by_cases ht : IsMin t
    · have hsrc : IsInitial d.source.cocone.pt :=
        d.source.isInitialCoconePt (fun s ↦ (isMin_iff_forall_not_lt.1 ht s.val s.property).elim)
      have htgt : IsInitial d.target.cocone.pt :=
        d.target.isInitialCoconePt (fun s ↦ (isMin_iff_forall_not_lt.1 ht s.val s.property).elim)
      have : IsIso d.map := isIso_of_isInitial hsrc htgt d.map
      infer_instance
    · exact hasLift_of_not_isMin q I hφ hlift d a b sq ht

end HomotopicalAlgebra.Projective.WellOrder
