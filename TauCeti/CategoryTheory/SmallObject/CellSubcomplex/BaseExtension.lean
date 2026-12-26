/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Extension

/-!
# Pointwise pushout extension of diagrams

A diagram with a chosen cocone from a constant base can be extended along a map out of that
base. The extended stages are chosen pushouts, and all structural maps are defined by their
universal properties. The same explicit construction also transports colimit cocones.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wK w v u

namespace PushoutExtension

noncomputable section

variable {C : Type u} [Category.{v} C] [HasPushouts C]
variable {K : Type wK} [Preorder K]
variable {X Z : C} (F : K ⥤ C) (base : (Functor.const K).obj X ⟶ F) (g : X ⟶ Z)

/-- One stage of the pointwise pushout extension. -/
@[expose, implicit_reducible]
def obj (j : K) : C := pushout (base.app j) g

/-- The map from an old stage to its extension. -/
@[expose, implicit_reducible]
def inl (j : K) : F.obj j ⟶ obj F base g j := pushout.inl (base.app j) g

/-- The map from the new base to an extended stage. -/
@[expose, implicit_reducible]
def inr (j : K) : Z ⟶ obj F base g j := pushout.inr (base.app j) g

/-- A transition between extended stages. -/
@[expose, implicit_reducible]
def map {j k : K} (φ : j ⟶ k) : obj F base g j ⟶ obj F base g k :=
  pushout.desc (F.map φ ≫ inl F base g k) (inr F base g k) (by
    have hb : base.app j ≫ F.map φ = base.app k := by
      simpa using (base.naturality φ).symm
    rw [← Category.assoc, hb]
    exact pushout.condition)

@[simp] lemma inl_map {j k : K} (φ : j ⟶ k) :
    inl F base g j ≫ map F base g φ = F.map φ ≫ inl F base g k := by
  apply pushout.inl_desc

@[simp] lemma inr_map {j k : K} (φ : j ⟶ k) :
    inr F base g j ≫ map F base g φ = inr F base g k := by
  apply pushout.inr_desc

/-- The pointwise pushout extension as a functor. -/
@[expose, implicit_reducible]
def diagram : K ⥤ C where
  obj := obj F base g
  map := map F base g
  map_id j := by
    apply pushout.hom_ext
    · change inl F base g j ≫ map F base g (𝟙 j) = inl F base g j ≫ 𝟙 _
      rw [inl_map]
      simp [inl]
    · change inr F base g j ≫ map F base g (𝟙 j) = inr F base g j ≫ 𝟙 _
      rw [inr_map]
      simp [inr]
  map_comp φ ψ := by
    apply pushout.hom_ext
    · calc
        inl F base g _ ≫ map F base g (φ ≫ ψ) =
            F.map (φ ≫ ψ) ≫ inl F base g _ := inl_map F base g _
        _ = (F.map φ ≫ F.map ψ) ≫ inl F base g _ := by rw [F.map_comp]
        _ = F.map φ ≫ (F.map ψ ≫ inl F base g _) := Category.assoc _ _ _
        _ = F.map φ ≫ (inl F base g _ ≫ map F base g ψ) := by rw [inl_map]
        _ = (F.map φ ≫ inl F base g _) ≫ map F base g ψ := (Category.assoc _ _ _).symm
        _ = (inl F base g _ ≫ map F base g φ) ≫ map F base g ψ := by rw [inl_map]
        _ = inl F base g _ ≫ (map F base g φ ≫ map F base g ψ) := Category.assoc _ _ _
    · calc
        inr F base g _ ≫ map F base g (φ ≫ ψ) = inr F base g _ := inr_map F base g _
        _ = inr F base g _ ≫ map F base g ψ := (inr_map F base g ψ).symm
        _ = (inr F base g _ ≫ map F base g φ) ≫ map F base g ψ := by
          rw [inr_map F base g φ, inr_map F base g ψ]
        _ = inr F base g _ ≫ (map F base g φ ≫ map F base g ψ) := Category.assoc _ _ _

@[simp] lemma diagram_obj (j : K) : (diagram F base g).obj j = obj F base g j := rfl

@[simp] lemma diagram_map {j k : K} (φ : j ⟶ k) :
    (diagram F base g).map φ = map F base g φ := rfl

/-- A pushout square remains a pushout after pointwise base extension. -/
lemma isPushout_map {j k : K} {A B : C} (p : A ⟶ B) (a : A ⟶ F.obj j)
    (b : B ⟶ F.obj k) (φ : j ⟶ k) (sq : IsPushout a p (F.map φ) b) :
    IsPushout (a ≫ inl F base g j) p (map F base g φ) (b ≫ inl F base g k) := by
  have hb : base.app j ≫ F.map φ = base.app k := by
    simpa using (base.naturality φ).symm
  exact IsPushout.baseChange p a (F.map φ) b (base.app j) g (base.app k) hb sq

/-- An isomorphism transition remains an isomorphism after pointwise base extension. -/
lemma isIso_map {j k : K} (φ : j ⟶ k) [IsIso (F.map φ)] : IsIso (map F base g φ) := by
  let sq : IsPushout (𝟙 _) (F.map φ) (F.map φ) (𝟙 _) := IsPushout.of_id_fst
  exact (isPushout_map F base g (F.map φ) (𝟙 _) (𝟙 _) φ sq).isIso_inl_of_isIso

variable [OrderBot K]
variable {Y : C} (ι : F ⟶ (Functor.const K).obj Y) (q : X ⟶ Y)
variable (hq : ∀ j, base.app j ≫ ι.app j = q)

/-- The target obtained by extending the target of a cocone. -/
@[expose, implicit_reducible]
def target : C := pushout q g

/-- The old target maps to the extended target. -/
@[expose, implicit_reducible]
def targetInl : Y ⟶ target g q := pushout.inl q g

/-- The new base maps to the extended target. -/
@[expose, implicit_reducible]
def targetInr : Z ⟶ target g q := pushout.inr q g

/-- One leg of the extended cocone. -/
@[expose, implicit_reducible]
def inclApp (j : K) : obj F base g j ⟶ target g q :=
  pushout.desc (ι.app j ≫ targetInl g q) (targetInr g q) (by
    calc
      base.app j ≫ (ι.app j ≫ targetInl g q) =
          (base.app j ≫ ι.app j) ≫ targetInl g q := (Category.assoc _ _ _).symm
      _ = q ≫ targetInl g q := by rw [hq]
      _ = g ≫ targetInr g q := pushout.condition)

omit [OrderBot K] in
@[simp] lemma inl_inclApp (j : K) :
    inl F base g j ≫ inclApp F base g ι q hq j = ι.app j ≫ targetInl g q := by
  apply pushout.inl_desc

omit [OrderBot K] in
@[simp] lemma inr_inclApp (j : K) :
    inr F base g j ≫ inclApp F base g ι q hq j = targetInr g q := by
  apply pushout.inr_desc

/-- The explicit cocone on the pointwise pushout extension. -/
@[expose, implicit_reducible]
def cocone : Cocone (diagram F base g) where
  pt := target g q
  ι :=
    { app := inclApp F base g ι q hq
      naturality j k φ := by
        apply pushout.hom_ext
        · change inl F base g j ≫ (map F base g φ ≫ inclApp F base g ι q hq k) =
            inl F base g j ≫ (inclApp F base g ι q hq j ≫ 𝟙 _)
          calc
            inl F base g j ≫ (map F base g φ ≫ inclApp F base g ι q hq k) =
                (inl F base g j ≫ map F base g φ) ≫ inclApp F base g ι q hq k :=
              (Category.assoc _ _ _).symm
            _ = (F.map φ ≫ inl F base g k) ≫ inclApp F base g ι q hq k := by rw [inl_map]
            _ = F.map φ ≫ (ι.app k ≫ targetInl g q) := by
              simp only [Category.assoc, inl_inclApp]
            _ = ι.app j ≫ targetInl g q := by
              rw [← Category.assoc, ι.naturality]
              simp
            _ = inl F base g j ≫ (inclApp F base g ι q hq j ≫ 𝟙 _) := by simp
        · calc
            inr F base g j ≫ (map F base g φ ≫ inclApp F base g ι q hq k) =
                (inr F base g j ≫ map F base g φ) ≫ inclApp F base g ι q hq k :=
              (Category.assoc _ _ _).symm
            _ = inr F base g k ≫ inclApp F base g ι q hq k := by rw [inr_map]
            _ = targetInr g q := inr_inclApp F base g ι q hq k
            _ = inr F base g j ≫ (inclApp F base g ι q hq j ≫ 𝟙 _) := by simp }



variable (hc : IsColimit (Cocone.mk Y ι))

/-- The cocone on old stages induced by a cocone on extended stages. -/
@[expose, implicit_reducible]
def sourceCocone (s : Cocone (diagram F base g)) : Cocone F where
  pt := s.pt
  ι :=
    { app j := inl F base g j ≫ s.ι.app j
      naturality j k φ := by
        calc
          F.map φ ≫ (inl F base g k ≫ s.ι.app k) =
              (F.map φ ≫ inl F base g k) ≫ s.ι.app k := (Category.assoc _ _ _).symm
          _ = (inl F base g j ≫ map F base g φ) ≫ s.ι.app k := by rw [inl_map]
          _ = inl F base g j ≫ (map F base g φ ≫ s.ι.app k) := Category.assoc _ _ _
          _ = inl F base g j ≫ (s.ι.app j ≫ ((Functor.const K).obj s.pt).map φ) := by
            have hs : map F base g φ ≫ s.ι.app k =
                s.ι.app j ≫ ((Functor.const K).obj s.pt).map φ := s.ι.naturality φ
            rw [hs]
          _ = (inl F base g j ≫ s.ι.app j) ≫ ((Functor.const K).obj s.pt).map φ :=
            (Category.assoc _ _ _).symm }

/-- The map from the new base induced by a cocone on extended stages. -/
@[expose, implicit_reducible]
def newBase (s : Cocone (diagram F base g)) : Z ⟶ s.pt := inr F base g ⊥ ≫ s.ι.app ⊥

/-- The induced map out of an extended colimit. -/
@[expose, implicit_reducible]
def desc (s : Cocone (diagram F base g)) : target g q ⟶ s.pt :=
  pushout.desc (hc.desc (sourceCocone F base g s)) (newBase F base g s) (by
    calc
      q ≫ hc.desc (sourceCocone F base g s) =
          base.app ⊥ ≫ (inl F base g ⊥ ≫ s.ι.app ⊥) := by
        rw [← hq ⊥, Category.assoc, hc.fac]
        rfl
      _ = g ≫ newBase F base g s := by
        simpa only [newBase, inl, inr, Category.assoc] using
          congrArg (fun q ↦ q ≫ s.ι.app ⊥) (pushout.condition : base.app ⊥ ≫
            pushout.inl (base.app ⊥) g = g ≫ pushout.inr (base.app ⊥) g))

@[simp] lemma targetInl_desc (s : Cocone (diagram F base g)) :
    targetInl g q ≫ desc F base g ι q hq hc s = hc.desc (sourceCocone F base g s) := by
  apply pushout.inl_desc

@[simp] lemma targetInr_desc (s : Cocone (diagram F base g)) :
    targetInr g q ≫ desc F base g ι q hq hc s = newBase F base g s := by
  apply pushout.inr_desc

lemma desc_fac (s : Cocone (diagram F base g)) (j : K) :
    (cocone F base g ι q hq).ι.app j ≫ desc F base g ι q hq hc s = s.ι.app j := by
  apply pushout.hom_ext
  · calc
      inl F base g j ≫ ((cocone F base g ι q hq).ι.app j ≫ desc F base g ι q hq hc s) =
          (inl F base g j ≫ inclApp F base g ι q hq j) ≫ desc F base g ι q hq hc s :=
        (Category.assoc _ _ _).symm
      _ = ι.app j ≫ hc.desc (sourceCocone F base g s) := by
        rw [inl_inclApp, Category.assoc, targetInl_desc]
      _ = inl F base g j ≫ s.ι.app j := hc.fac _ _
  · let φ : (⊥ : K) ⟶ j := homOfLE bot_le
    calc
      inr F base g j ≫ ((cocone F base g ι q hq).ι.app j ≫ desc F base g ι q hq hc s) =
          (inr F base g j ≫ inclApp F base g ι q hq j) ≫ desc F base g ι q hq hc s :=
        (Category.assoc _ _ _).symm
      _ = inr F base g ⊥ ≫ s.ι.app ⊥ := by rw [inr_inclApp, targetInr_desc]; rfl
      _ = inr F base g ⊥ ≫ ((diagram F base g).map φ ≫ s.ι.app j) := by
        have hs : map F base g φ ≫ s.ι.app j = s.ι.app ⊥ ≫ 𝟙 _ := by
          simpa using s.ι.naturality φ
        change inr F base g ⊥ ≫ s.ι.app ⊥ =
          inr F base g ⊥ ≫ (map F base g φ ≫ s.ι.app j)
        rw [hs]
        simp
      _ = inr F base g j ≫ s.ι.app j := by
        rw [← Category.assoc]
        change (inr F base g ⊥ ≫ map F base g φ) ≫ s.ι.app j = _
        rw [inr_map]

lemma desc_uniq (s : Cocone (diagram F base g)) (m : target g q ⟶ s.pt)
    (hm : ∀ j, (cocone F base g ι q hq).ι.app j ≫ m = s.ι.app j) :
    m = desc F base g ι q hq hc s := by
  apply pushout.hom_ext
  · change targetInl g q ≫ m = targetInl g q ≫ desc F base g ι q hq hc s
    rw [targetInl_desc]
    refine hc.uniq (sourceCocone F base g s) (targetInl g q ≫ m) ?_
    intro j
    calc
      ι.app j ≫ (targetInl g q ≫ m) =
          (ι.app j ≫ targetInl g q) ≫ m := (Category.assoc _ _ _).symm
      _ = (inl F base g j ≫ inclApp F base g ι q hq j) ≫ m := by rw [inl_inclApp]
      _ = inl F base g j ≫ (inclApp F base g ι q hq j ≫ m) := Category.assoc _ _ _
      _ = inl F base g j ≫ s.ι.app j := by
        have hm' : inclApp F base g ι q hq j ≫ m = s.ι.app j := hm j
        rw [hm']
      _ = (sourceCocone F base g s).ι.app j := rfl
  · change targetInr g q ≫ m = targetInr g q ≫ desc F base g ι q hq hc s
    rw [targetInr_desc]
    calc
      targetInr g q ≫ m =
          (inr F base g ⊥ ≫ inclApp F base g ι q hq ⊥) ≫ m := by rw [inr_inclApp]
      _ = inr F base g ⊥ ≫ (inclApp F base g ι q hq ⊥ ≫ m) := Category.assoc _ _ _
      _ = newBase F base g s := by
        have hm' : inclApp F base g ι q hq ⊥ ≫ m = s.ι.app ⊥ := hm ⊥
        rw [hm']
        rfl

/-- Pointwise pushout extension transports an explicitly given colimit cocone. -/
def isColimit : IsColimit (cocone F base g ι q hq) where
  desc := desc F base g ι q hq hc
  fac := desc_fac F base g ι q hq hc
  uniq := desc_uniq F base g ι q hq hc

end
end PushoutExtension

universe wJ

variable {C : Type u} [Category.{v} C] [HasPushouts C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The constant-base cocone associated to a diagram on an order with bottom. -/
@[expose, implicit_reducible]
def bottomBase (F : J ⥤ C) : (Functor.const J).obj (F.obj ⊥) ⟶ F where
  app j := F.map (homOfLE bot_le)
  naturality j k φ := by
    simp only [Functor.const_obj_map, ← F.map_comp]
    exact (Category.id_comp _).trans (congrArg F.map (by subsingleton))

/-- A compatible extension of the bottom object of a selected-cell subdiagram. -/
structure BaseChange (d : SubcellDiagram h) where
  /-- The new bottom object. -/
  base : C
  /-- The map from the old bottom object. -/
  incl : d.F.obj ⊥ ⟶ base
  /-- The comparison from the new bottom to the original presentation. -/
  toOriginal : base ⟶ h.F.obj ⊥
  /-- The two comparisons agree on the old bottom. -/
  comm : incl ≫ toOriginal = d.toOriginal.app ⊥

namespace BaseChange

variable {d : SubcellDiagram h} (b : BaseChange d)

/-- The comparison from one extended stage to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def toOriginalApp (j : J) :
    PushoutExtension.obj d.F (bottomBase d.F) b.incl j ⟶ h.F.obj j :=
  pushout.desc (d.toOriginal.app j) (b.toOriginal ≫ h.F.map (homOfLE bot_le)) (by
    change d.F.map (homOfLE bot_le) ≫ d.toOriginal.app j = _
    calc
      d.F.map (homOfLE bot_le) ≫ d.toOriginal.app j =
          d.toOriginal.app ⊥ ≫ h.F.map (homOfLE bot_le) := d.toOriginal.naturality _
      _ = b.incl ≫ (b.toOriginal ≫ h.F.map (homOfLE bot_le)) := by
        rw [← Category.assoc, b.comm])

@[simp] lemma inl_toOriginalApp (j : J) :
    PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫ toOriginalApp b j =
      d.toOriginal.app j := by
  apply pushout.inl_desc

@[simp] lemma inr_toOriginalApp (j : J) :
    PushoutExtension.inr d.F (bottomBase d.F) b.incl j ≫ toOriginalApp b j =
      b.toOriginal ≫ h.F.map (homOfLE bot_le) := by
  apply pushout.inr_desc

/-- The natural comparison from the explicit base extension to the original diagram. -/
@[expose, implicit_reducible]
noncomputable def comparison :
    PushoutExtension.diagram d.F (bottomBase d.F) b.incl ⟶ h.F where
  app := toOriginalApp b
  naturality j k φ := by
    apply pushout.hom_ext
    · change PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫
        (PushoutExtension.map d.F (bottomBase d.F) b.incl φ ≫ toOriginalApp b k) =
        PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫
          (toOriginalApp b j ≫ h.F.map φ)
      calc
        _ = (PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫
            PushoutExtension.map d.F (bottomBase d.F) b.incl φ) ≫ toOriginalApp b k :=
          (Category.assoc _ _ _).symm
        _ = (d.F.map φ ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl k) ≫
            toOriginalApp b k := by rw [PushoutExtension.inl_map]
        _ = d.F.map φ ≫ d.toOriginal.app k := by
          rw [Category.assoc, inl_toOriginalApp]
        _ = d.toOriginal.app j ≫ h.F.map φ := d.toOriginal.naturality φ
        _ = (PushoutExtension.inl d.F (bottomBase d.F) b.incl j ≫ toOriginalApp b j) ≫
            h.F.map φ := by rw [inl_toOriginalApp]
        _ = _ := Category.assoc _ _ _
    · change PushoutExtension.inr d.F (bottomBase d.F) b.incl j ≫
        (PushoutExtension.map d.F (bottomBase d.F) b.incl φ ≫ toOriginalApp b k) =
        PushoutExtension.inr d.F (bottomBase d.F) b.incl j ≫
          (toOriginalApp b j ≫ h.F.map φ)
      have hb : h.F.map (homOfLE (bot_le : ⊥ ≤ k)) =
          h.F.map (homOfLE (bot_le : ⊥ ≤ j)) ≫ h.F.map φ := by
        rw [← h.F.map_comp]
        apply congrArg h.F.map
        subsingleton
      calc
        _ = (PushoutExtension.inr d.F (bottomBase d.F) b.incl j ≫
            PushoutExtension.map d.F (bottomBase d.F) b.incl φ) ≫ toOriginalApp b k :=
          (Category.assoc _ _ _).symm
        _ = PushoutExtension.inr d.F (bottomBase d.F) b.incl k ≫ toOriginalApp b k := by
          rw [PushoutExtension.inr_map]
        _ = b.toOriginal ≫ h.F.map (homOfLE bot_le) := inr_toOriginalApp b k
        _ = b.toOriginal ≫ (h.F.map (homOfLE (bot_le : ⊥ ≤ j)) ≫ h.F.map φ) := by rw [hb]
        _ = (PushoutExtension.inr d.F (bottomBase d.F) b.incl j ≫ toOriginalApp b j) ≫
            h.F.map φ := by rw [inr_toOriginalApp, Category.assoc]
        _ = _ := Category.assoc _ _ _

@[simp] lemma comparison_app (j : J) : (comparison b).app j = toOriginalApp b j := rfl

/-- The selected-cell subdiagram obtained by explicitly pushing out every stage along `b`. -/
@[expose, implicit_reducible]
noncomputable def subdiagram : SubcellDiagram h where
  cells := d.cells
  F := PushoutExtension.diagram d.F (bottomBase d.F) b.incl
  toOriginal := comparison b
  isWellOrderContinuous := ⟨fun m hm ↦ ⟨by
    let _ : OrderBot (Set.Iio m) :=
      { bot := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
        bot_le j := bot_le }
    let E := (Set.principalSegIio m).monotone.functor
    let F' := E ⋙ d.F
    let base' := Functor.whiskerLeft E (bottomBase d.F)
    let ι' := ((Set.principalSegIio m).cocone d.F).ι
    let hc := d.F.isColimitOfIsWellOrderContinuous m hm
    let q := PushoutExtension.isColimit F' base' b.incl ι' ((bottomBase d.F).app m) (by
      intro j
      change d.F.map (homOfLE bot_le) ≫
        d.F.map (homOfLE (show E.obj j ≤ (Set.principalSegIio m).top from
          le_of_lt j.property)) = _
      rw [← d.F.map_comp]
      apply congrArg d.F.map
      subsingleton) hc
    exact q⟩⟩
  target := PushoutExtension.target b.incl d.arrow
  incl := (PushoutExtension.cocone d.F (bottomBase d.F) b.incl d.incl d.arrow (by
      intro j
      change d.F.map (homOfLE bot_le) ≫ d.incl.app j = d.incl.app ⊥
      simp)).ι
  isColimit := PushoutExtension.isColimit d.F (bottomBase d.F) b.incl d.incl d.arrow (by
      intro j
      change d.F.map (homOfLE bot_le) ≫ d.incl.app j = d.incl.app ⊥
      simp) d.isColimit
  cellular j hj hc := by
    let a := d.attachment j hj hc
    refine ⟨a.A, a.B, a.generator,
      a.attaching ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl j,
      a.inclusion ≫ PushoutExtension.inl d.F (bottomBase d.F) b.incl (Order.succ j),
      a.generator_mem, ?_, ?_⟩
    · exact PushoutExtension.isPushout_map d.F (bottomBase d.F) b.incl a.generator
        a.attaching a.inclusion (homOfLE (Order.le_succ j)) a.sub
    · simpa only [comparison_app, Category.assoc, inl_toOriginalApp] using a.original
  isIso_of_not_mem j hj hc := by
    let _ := d.isIso_of_not_mem j hj hc
    exact PushoutExtension.isIso_map d.F (bottomBase d.F) b.incl
      (homOfLE (Order.le_succ j))

/-- Base extension preserves selection. -/
@[simp] lemma subdiagram_cells : (subdiagram b).cells = d.cells := rfl

/-- Base extension computes objects by pointwise pushouts. -/
@[simp] lemma subdiagram_obj (j : J) : (subdiagram b).F.obj j =
    PushoutExtension.obj d.F (bottomBase d.F) b.incl j := rfl

/-- Base extension computes original comparisons by the explicit pushout descent. -/
@[simp] lemma subdiagram_toOriginal (j : J) :
    (subdiagram b).toOriginal.app j = toOriginalApp b j := rfl

end BaseChange

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
