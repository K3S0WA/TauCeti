/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomotopyColimits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Yoneda

/-!
# Homotopy Kan extensions

A localized functor induced by a morphism of localizers has universal left and right extension
properties for objects of the localized categories. These are the homotopy left and right Kan
extension properties. They are formulated by the same Hom bijections as homotopy colimit cocones
and homotopy limit cones, with the localized restriction functor replacing localized constant
diagrams.

The universal properties are independent of the chosen localizations, invariant under weak
equivalent replacements, and detected by comparisons through compatible derived adjunctions.
Structured and costructured arrows provide the canonical comparison isomorphisms. Restriction
also preserves localized constant diagrams, and composing a homotopy left Kan extension with a
cocone detects homotopy colimits of the source and target diagrams equivalently.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.3.20.
* J. Lurie, *Higher topos theory*, text after Proposition A.2.8.7 and Remark A.2.8.8.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vA uA vB uB vHA uHA vHB uHB

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {WA : MorphismProperty A} {WB : MorphismProperty B}
  {HA : Type uHA} [Category.{vHA} HA] {HB : Type uHB} [Category.{vHB} HB]

universe vD uD vD' uD' vM uM

section DiagramRestriction

variable {D : Type uD} [SmallCategory D] {D' : Type uD'} [SmallCategory D']
  {M : Type uM} [Category.{vM} M] (W : MorphismProperty M) (f : D ⥤ D')

/-- Restriction of diagrams is a morphism of localizers for levelwise morphism properties.
The functor is exposed so that candidate arrows and the ordinary Kan adjunctions can use it. -/
@[expose] def restrictionLocalizerMorphism :
    LocalizerMorphism (W.functorCategory D') (W.functorCategory D) where
  functor := (Functor.whiskeringLeft D D' M).obj f
  map _ _ _ hτ d := hτ (f.obj d)

/-- The underlying functor of diagram restriction. -/
lemma restrictionLocalizerMorphism_functor :
    (restrictionLocalizerMorphism W f).functor = (Functor.whiskeringLeft D D' M).obj f := (rfl)

end DiagramRestriction

section Left

variable (Φ : LocalizerMorphism WB WA) (LB : B ⥤ HB) [LB.IsLocalization WB]
  (LA : A ⥤ HA) [LA.IsLocalization WA]

/-- The Hom map induced by a candidate homotopy left Kan extension. -/
def homotopyLeftKanMap {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) {Z : HB}
    (g : LB.obj G ⟶ Z) : LA.obj F ⟶ (Φ.localizedFunctor LB LA).obj Z :=
  LA.map η ≫ (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G ≫
    (Φ.localizedFunctor LB LA).map g

/-- The defining equation for the candidate left Kan Hom map. -/
lemma homotopyLeftKanMap_eq {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) {Z : HB}
    (g : LB.obj G ⟶ Z) :
    homotopyLeftKanMap Φ LB LA η g = LA.map η ≫
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G ≫
        (Φ.localizedFunctor LB LA).map g := (rfl)

/-- A candidate exhibits a homotopy left Kan extension when its localized arrow is universal. -/
def IsHomotopyLeftKanExtension {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) : Prop :=
  Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk (LA.map η ≫
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G) :
      StructuredArrow (LA.obj F) (Φ.localizedFunctor LB LA)))

/-- The defining restatement of the homotopy left Kan universal property. -/
lemma isHomotopyLeftKanExtension_def {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB LA η = Nonempty (StructuredArrow.IsUniversal
      (StructuredArrow.mk (LA.map η ≫
        (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G) :
          StructuredArrow (LA.obj F) (Φ.localizedFunctor LB LA))) := (rfl)

namespace IsHomotopyLeftKanExtension

variable {F : A} {G : B} {η : F ⟶ Φ.functor.obj G}

/-- The map to another localized object induced by the left Kan universal property. -/
def desc (h : IsHomotopyLeftKanExtension Φ LB LA η) {Z : HB}
    (τ : LA.obj F ⟶ (Φ.localizedFunctor LB LA).obj Z) : LB.obj G ⟶ Z :=
  h.some.desc (StructuredArrow.mk τ : StructuredArrow (LA.obj F)
    (Φ.localizedFunctor LB LA))

/-- The induced map has the prescribed image under the candidate left Kan Hom map. -/
lemma desc_spec (h : IsHomotopyLeftKanExtension Φ LB LA η) {Z : HB}
    (τ : LA.obj F ⟶ (Φ.localizedFunctor LB LA).obj Z) :
    homotopyLeftKanMap Φ LB LA η (desc Φ LB LA h τ) = τ := by
  simpa only [homotopyLeftKanMap_eq, desc, StructuredArrow.mk_hom_eq_self, Category.assoc] using
    h.some.fac (StructuredArrow.mk τ : StructuredArrow (LA.obj F)
      (Φ.localizedFunctor LB LA))

/-- Eliminate the left Kan universal property into its Hom bijections. -/
lemma bijective (h : IsHomotopyLeftKanExtension Φ LB LA η) (Z : HB) :
    Function.Bijective (homotopyLeftKanMap Φ LB LA η (Z := Z)) := by
  constructor
  · intro g₁ g₂ hg
    apply h.some.hom_ext
    simpa only [StructuredArrow.mk_hom_eq_self, homotopyLeftKanMap_eq, Category.assoc] using hg
  · intro τ
    exact ⟨desc Φ LB LA h τ, desc_spec Φ LB LA h τ⟩

/-- Construct the left Kan universal property from its Hom bijections. -/
lemma of_bijective
    (h : ∀ Z : HB, Function.Bijective (homotopyLeftKanMap Φ LB LA η (Z := Z))) :
    IsHomotopyLeftKanExtension Φ LB LA η := by
  rw [isHomotopyLeftKanExtension_def]
  refine ⟨IsInitial.ofUniqueHom
    (fun c => StructuredArrow.homMk ((h c.right).2 c.hom).choose ?_)
    (fun c m => ?_)⟩
  · simpa only [StructuredArrow.mk_hom_eq_self, homotopyLeftKanMap_eq, Category.assoc] using
      ((h c.right).2 c.hom).choose_spec
  · apply StructuredArrow.hom_ext
    apply (h c.right).1
    rw [homotopyLeftKanMap_eq]
    simpa only [StructuredArrow.homMk_right, StructuredArrow.mk_hom_eq_self,
      homotopyLeftKanMap_eq, Category.assoc] using
      m.w.trans ((h c.right).2 c.hom).choose_spec.symm

end IsHomotopyLeftKanExtension

/-- Postcomposition with the identity returns the localized candidate arrow. -/
lemma homotopyLeftKanMap_id {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    homotopyLeftKanMap Φ LB LA η (𝟙 (LB.obj G)) = LA.map η ≫
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G := by
  simp [homotopyLeftKanMap_eq]

/-- The candidate left Kan Hom map respects composition. -/
lemma homotopyLeftKanMap_comp {F : A} {G : B} (η : F ⟶ Φ.functor.obj G)
    {Y Z : HB} (g : LB.obj G ⟶ Y) (k : Y ⟶ Z) :
    homotopyLeftKanMap Φ LB LA η (g ≫ k) = homotopyLeftKanMap Φ LB LA η g ≫
      (Φ.localizedFunctor LB LA).map k := by
  simp [homotopyLeftKanMap_eq, Category.assoc]

/-- The candidate Hom map under precomposition of the source arrow. -/
lemma homotopyLeftKanMap_precompose {F F' : A} {G : B} (τ : F' ⟶ F)
    (η : F ⟶ Φ.functor.obj G) {Z : HB} (g : LB.obj G ⟶ Z) :
    homotopyLeftKanMap Φ LB LA (τ ≫ η) g = LA.map τ ≫
      homotopyLeftKanMap Φ LB LA η g := by
  simp [homotopyLeftKanMap_eq, Category.assoc]

/-- The left Kan property is invariant under a weak-equivalent replacement of its source. -/
theorem isHomotopyLeftKanExtension_precompose_iff {F F' : A} {G : B} (τ : F' ⟶ F)
    (hτ : WA τ) (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB LA (τ ≫ η) ↔ IsHomotopyLeftKanExtension Φ LB LA η := by
  let e := Localization.isoOfHom LA WA τ hτ
  constructor
  · intro h
    apply IsHomotopyLeftKanExtension.of_bijective
    intro Z
    let E := Iso.homCongr e.symm (Iso.refl ((Φ.localizedFunctor LB LA).obj Z))
    apply (Equiv.comp_bijective (homotopyLeftKanMap Φ LB LA η) E).mp
    have heq : E ∘ homotopyLeftKanMap Φ LB LA η =
        homotopyLeftKanMap Φ LB LA (τ ≫ η) := by
      funext g
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
      exact (homotopyLeftKanMap_precompose Φ LB LA τ η g).symm
    rw [heq]
    exact IsHomotopyLeftKanExtension.bijective Φ LB LA h Z
  · intro h
    apply IsHomotopyLeftKanExtension.of_bijective
    intro Z
    let E := Iso.homCongr e.symm (Iso.refl ((Φ.localizedFunctor LB LA).obj Z))
    have heq : E ∘ homotopyLeftKanMap Φ LB LA η =
        homotopyLeftKanMap Φ LB LA (τ ≫ η) := by
      funext g
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
      exact (homotopyLeftKanMap_precompose Φ LB LA τ η g).symm
    rw [← heq]
    exact (Equiv.comp_bijective (homotopyLeftKanMap Φ LB LA η) E).mpr
      (IsHomotopyLeftKanExtension.bijective Φ LB LA h Z)

/-- The candidate Hom map under postcomposition by a map of candidates. -/
lemma homotopyLeftKanMap_postcompose {F : A} {G G' : B} (η : F ⟶ Φ.functor.obj G)
    (w : G ⟶ G') {Z : HB} (g : LB.obj G' ⟶ Z) :
    homotopyLeftKanMap Φ LB LA (η ≫ Φ.functor.map w) g =
      homotopyLeftKanMap Φ LB LA η (LB.map w ≫ g) := by
  have hw := (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.naturality w
  simp only [Functor.comp_map] at hw
  simp only [homotopyLeftKanMap_eq, LA.map_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hw]

/-- The left Kan property is invariant under a weak equivalence of its candidate. -/
theorem isHomotopyLeftKanExtension_postcompose_iff {F : A} {G G' : B}
    (η : F ⟶ Φ.functor.obj G) (w : G ⟶ G') (hw : WB w) :
    IsHomotopyLeftKanExtension Φ LB LA (η ≫ Φ.functor.map w) ↔
      IsHomotopyLeftKanExtension Φ LB LA η := by
  let e := Localization.isoOfHom LB WB w hw
  rw [isHomotopyLeftKanExtension_def, isHomotopyLeftKanExtension_def]
  apply Equiv.nonempty_congr (IsInitial.equivOfIso (StructuredArrow.isoMk e ?_)).symm
  rw [Localization.isoOfHom_hom]
  have hw := (CatCommSq.iso Φ.functor LB LA
    (Φ.localizedFunctor LB LA)).hom.naturality w
  simp only [Functor.comp_map] at hw
  simp only [StructuredArrow.mk_hom_eq_self, LA.map_comp, Category.assoc]
  rw [hw]

namespace IsHomotopyLeftKanExtension

variable {F : A} {G G' : B} {η : F ⟶ Φ.functor.obj G} {η' : F ⟶ Φ.functor.obj G'}

/-- The canonical isomorphism between two homotopy left Kan-extension candidates. -/
def comparisonIso (h : IsHomotopyLeftKanExtension Φ LB LA η)
    (h' : IsHomotopyLeftKanExtension Φ LB LA η') : LB.obj G ≅ LB.obj G' where
  hom := desc Φ LB LA h (LA.map η' ≫
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G')
  inv := desc Φ LB LA h' (LA.map η ≫
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G)
  hom_inv_id := by
    apply (bijective Φ LB LA h (LB.obj G)).1
    rw [homotopyLeftKanMap_comp, homotopyLeftKanMap_id, desc_spec, Category.assoc,
      ← homotopyLeftKanMap_eq, desc_spec]
  inv_hom_id := by
    apply (bijective Φ LB LA h' (LB.obj G')).1
    rw [homotopyLeftKanMap_comp, homotopyLeftKanMap_id, desc_spec, Category.assoc,
      ← homotopyLeftKanMap_eq, desc_spec]

/-- The forward comparison is compatible with the candidate arrows. -/
lemma comparisonIso_hom_comp (h : IsHomotopyLeftKanExtension Φ LB LA η)
    (h' : IsHomotopyLeftKanExtension Φ LB LA η') :
    homotopyLeftKanMap Φ LB LA η (comparisonIso Φ LB LA h h').hom = LA.map η' ≫
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G' :=
  desc_spec Φ LB LA h _

/-- The inverse comparison is compatible with the candidate arrows. -/
lemma comparisonIso_inv_comp (h : IsHomotopyLeftKanExtension Φ LB LA η)
    (h' : IsHomotopyLeftKanExtension Φ LB LA η') :
    homotopyLeftKanMap Φ LB LA η' (comparisonIso Φ LB LA h h').inv = LA.map η ≫
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G :=
  desc_spec Φ LB LA h' _

/-- The comparison isomorphism is the unique isomorphism compatible with both candidates. -/
lemma comparisonIso_unique (h : IsHomotopyLeftKanExtension Φ LB LA η)
    (h' : IsHomotopyLeftKanExtension Φ LB LA η') (e : LB.obj G ≅ LB.obj G')
    (he : homotopyLeftKanMap Φ LB LA η e.hom = LA.map η' ≫
      (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app G') :
    e = comparisonIso Φ LB LA h h' := by
  apply Iso.ext
  apply (bijective Φ LB LA h (LB.obj G')).1
  exact he.trans (comparisonIso_hom_comp Φ LB LA h h').symm

end IsHomotopyLeftKanExtension

end Left

section DiagramColimit

universe vH uH vHD uHD vHD' uHD'

variable {D : Type uD} [SmallCategory D] {D' : Type uD'} [SmallCategory D']
  {M : Type uM} [Category.{vM} M] [HasColimitsOfShape D M] [HasColimitsOfShape D' M]
  (W : MorphismProperty M) (f : D ⥤ D')
  {H : Type uH} [Category.{vH} H] {HD : Type uHD} [Category.{vHD} HD]
  {HD' : Type uHD'} [Category.{vHD'} HD']
  (L : M ⥤ H) [L.IsLocalization W]
  (LD : (D ⥤ M) ⥤ HD) [LD.IsLocalization (W.functorCategory D)]
  (LD' : (D' ⥤ M) ⥤ HD') [LD'.IsLocalization (W.functorCategory D')]

/-- Localized constant-diagram functors are compatible with restriction along an index functor. -/
def homotopyConstRestrictionIso :
    homotopyConst W L LD' ⋙ (restrictionLocalizerMorphism W f).localizedFunctor LD' LD ≅
      homotopyConst W L LD := by
  let R := (restrictionLocalizerMorphism W f).localizedFunctor LD' LD
  let H₀ := homotopyConst W L LD'
  let H₁ := homotopyConst W L LD
  let _ : CatCommSq ((Functor.whiskeringLeft D D' M).obj f) LD' LD R := by
    -- Normalize the commuting square to precomposition by `f`.
    change CatCommSq (restrictionLocalizerMorphism W f).functor LD' LD R
    infer_instance
  let a₁ : L ⋙ (H₀ ⋙ R) ≅ Functor.const D ⋙ LD :=
    (Functor.associator L H₀ R).symm ≪≫
      Functor.isoWhiskerRight (homotopyConstFac W L LD') R ≪≫
      Functor.associator (Functor.const D') LD' R ≪≫
      Functor.isoWhiskerLeft (Functor.const D')
        (CatCommSq.iso ((Functor.whiskeringLeft D D' M).obj f) LD' LD R).symm ≪≫
      (Functor.associator (Functor.const D')
        ((Functor.whiskeringLeft D D' M).obj f) LD).symm ≪≫
      -- Precomposition turns the constant diagram on `D'` into the one on `D`.
      eqToIso (by rfl)
  letI : Localization.Lifting L W (Functor.const D ⋙ LD) (H₀ ⋙ R) := ⟨a₁⟩
  letI : Localization.Lifting L W (Functor.const D ⋙ LD) H₁ :=
    ⟨homotopyConstFac W L LD⟩
  -- Expose the local abbreviations before applying the lifting API.
  change H₀ ⋙ R ≅ H₁
  exact Localization.liftNatIso L W (Functor.const D ⋙ LD) (Functor.const D ⋙ LD)
    (H₀ ⋙ R) H₁ (Iso.refl _)

omit [HasColimitsOfShape D M] [HasColimitsOfShape D' M] in
/-- The homotopy-left-Kan Hom map is compatible with the composite cocone and the localized
constant-diagram comparison. -/
lemma homotopyLeftKanMap_homotopyColimitMap_comp {F : D ⥤ M} {G : D' ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism W f).functor.obj G)
    (c : Cocone G) {Y : H} (g : L.obj c.pt ⟶ Y) :
    homotopyLeftKanMap (restrictionLocalizerMorphism W f) LD' LD η
        (homotopyColimitMap W L LD' c g) ≫
      (homotopyConstRestrictionIso W f L LD LD').hom.app Y =
    homotopyColimitMap W L LD ((Cocone.precompose η).obj (c.whisker f)) g := by
  dsimp only [Cocone.precompose, Cocone.whisker]
  rw [homotopyLeftKanMap_eq]
  -- Use precomposition itself so that `η` and the composite cocone have the same diagram.
  change F ⟶ f ⋙ G at η
  let _ : CatCommSq ((Functor.whiskeringLeft D D' M).obj f) LD' LD
      ((restrictionLocalizerMorphism W f).localizedFunctor LD' LD) := by
    -- The commuting square uses that same restriction functor.
    change CatCommSq (restrictionLocalizerMorphism W f).functor LD' LD
      ((restrictionLocalizerMorphism W f).localizedFunctor LD' LD)
    infer_instance
  -- Normalize the commuting square and the localized constant comparison together.
  with_unfolding_all change
    (LD.map η ≫
      (CatCommSq.iso ((Functor.whiskeringLeft D D' M).obj f) LD' LD
        ((restrictionLocalizerMorphism W f).localizedFunctor LD' LD)).hom.app G ≫
      ((restrictionLocalizerMorphism W f).localizedFunctor LD' LD).map
        (homotopyColimitMap W L LD' c g)) ≫
      (homotopyConstRestrictionIso W f L LD LD').hom.app Y =
    homotopyColimitMap W L LD { pt := c.pt, ι := η ≫ Functor.whiskerLeft f c.ι } g
  simp only [homotopyColimitMap_eq, homotopyColimitCoconeι_eq,
    Functor.map_comp, Category.assoc]
  have hn := (homotopyConstRestrictionIso W f L LD LD').hom.naturality g
  simp only [Functor.comp_map] at hn
  rw [hn]
  simp [homotopyConstRestrictionIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Category.assoc]

omit [HasColimitsOfShape D M] [HasColimitsOfShape D' M] in
/-- A cocone on the target of a homotopy left Kan extension exhibits a homotopy colimit exactly
when its composite with the extension exhibits one on the source. -/
theorem isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff {F : D ⥤ M} {G : D' ⥤ M}
    (η : F ⟶ (restrictionLocalizerMorphism W f).functor.obj G)
    (h : IsHomotopyLeftKanExtension (restrictionLocalizerMorphism W f) LD' LD η)
    (c : Cocone G) :
    IsHomotopyColimitCocone W L LD' c ↔
      IsHomotopyColimitCocone W L LD ((Cocone.precompose η).obj (c.whisker f)) := by
  have point (Y : H) :
      Function.Bijective (homotopyColimitMap W L LD' c (Y := Y)) ↔
        Function.Bijective (homotopyColimitMap W L LD
          ((Cocone.precompose η).obj (c.whisker f)) (Y := Y)) := by
    let e := Iso.homCongr (Iso.refl (LD.obj F)) ((homotopyConstRestrictionIso W f L LD LD').app Y)
    have heq : homotopyColimitMap W L LD ((Cocone.precompose η).obj (c.whisker f)) (Y := Y) =
      e ∘ (homotopyLeftKanMap (restrictionLocalizerMorphism W f) LD' LD η ∘
        homotopyColimitMap W L LD' c (Y := Y)) := by
      funext g
      simpa only [e, Function.comp_apply, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
      Iso.app_hom, Category.comp_id, Category.id_comp] using
        (homotopyLeftKanMap_homotopyColimitMap_comp W f L LD LD' η c g).symm
    have hB := IsHomotopyLeftKanExtension.bijective
      (restrictionLocalizerMorphism W f) LD' LD h (homotopyConst W L LD' |>.obj Y)
    calc
      Function.Bijective (homotopyColimitMap W L LD' c (Y := Y)) ↔
          Function.Bijective (homotopyLeftKanMap (restrictionLocalizerMorphism W f) LD' LD η ∘
            homotopyColimitMap W L LD' c (Y := Y)) :=
        (Function.Bijective.of_comp_iff' hB _).symm
      _ ↔ Function.Bijective (e ∘ (homotopyLeftKanMap
            (restrictionLocalizerMorphism W f) LD' LD η ∘ homotopyColimitMap W L LD' c (Y := Y))) :=
        (Equiv.comp_bijective _ e).symm
      _ ↔ Function.Bijective (homotopyColimitMap W L LD
            ((Cocone.precompose η).obj (c.whisker f)) (Y := Y)) := by rw [heq]
  constructor
  · intro hc
    apply IsHomotopyColimitCocone.of_bijective
    intro Y
    exact (point Y).1 (IsHomotopyColimitCocone.bijective W L LD' hc Y)
  · intro hc
    apply IsHomotopyColimitCocone.of_bijective
    intro Y
    exact (point Y).2 (IsHomotopyColimitCocone.bijective W L LD hc Y)

end DiagramColimit

section Right

variable (Φ : LocalizerMorphism WA WB) (LA : A ⥤ HA) [LA.IsLocalization WA]
  (LB : B ⥤ HB) [LB.IsLocalization WB]

/-- The Hom map induced by a candidate homotopy right Kan extension. -/
def homotopyRightKanMap {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) {Z : HA}
    (g : Z ⟶ LA.obj G) : (Φ.localizedFunctor LA LB).obj Z ⟶ LB.obj F :=
  (Φ.localizedFunctor LA LB).map g ≫
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η

/-- The defining equation for the candidate right Kan Hom map. -/
lemma homotopyRightKanMap_eq {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) {Z : HA}
    (g : Z ⟶ LA.obj G) :
    homotopyRightKanMap Φ LA LB η g = (Φ.localizedFunctor LA LB).map g ≫
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η := (rfl)

/-- A candidate exhibits a homotopy right Kan extension when its localized arrow is universal. -/
def IsHomotopyRightKanExtension {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) : Prop :=
  Nonempty (CostructuredArrow.IsUniversal (CostructuredArrow.mk
    ((CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η) :
      CostructuredArrow (Φ.localizedFunctor LA LB) (LB.obj F)))

/-- The defining restatement of the homotopy right Kan universal property. -/
lemma isHomotopyRightKanExtension_def {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension Φ LA LB η = Nonempty (CostructuredArrow.IsUniversal
      (CostructuredArrow.mk
        ((CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η) :
          CostructuredArrow (Φ.localizedFunctor LA LB) (LB.obj F))) :=
  (rfl)

namespace IsHomotopyRightKanExtension

variable {G : A} {F : B} {η : Φ.functor.obj G ⟶ F}

/-- The map from another localized object induced by the right Kan universal property. -/
def lift (h : IsHomotopyRightKanExtension Φ LA LB η) {Z : HA}
    (τ : (Φ.localizedFunctor LA LB).obj Z ⟶ LB.obj F) : Z ⟶ LA.obj G :=
  h.some.lift (CostructuredArrow.mk τ : CostructuredArrow
    (Φ.localizedFunctor LA LB) (LB.obj F))

/-- The induced map has the prescribed image under the candidate right Kan Hom map. -/
lemma lift_spec (h : IsHomotopyRightKanExtension Φ LA LB η) {Z : HA}
    (τ : (Φ.localizedFunctor LA LB).obj Z ⟶ LB.obj F) :
    homotopyRightKanMap Φ LA LB η (lift Φ LA LB h τ) = τ := by
  simpa only [homotopyRightKanMap_eq, lift, CostructuredArrow.mk_hom_eq_self, Category.assoc] using
    h.some.fac (CostructuredArrow.mk τ : CostructuredArrow
      (Φ.localizedFunctor LA LB) (LB.obj F))

/-- Eliminate the right Kan universal property into its Hom bijections. -/
lemma bijective (h : IsHomotopyRightKanExtension Φ LA LB η) (Z : HA) :
    Function.Bijective (homotopyRightKanMap Φ LA LB η (Z := Z)) := by
  constructor
  · intro g₁ g₂ hg
    apply h.some.hom_ext
    simpa only [CostructuredArrow.mk_hom_eq_self, homotopyRightKanMap_eq, Category.assoc] using hg
  · intro τ
    exact ⟨lift Φ LA LB h τ, lift_spec Φ LA LB h τ⟩

/-- Construct the right Kan universal property from its Hom bijections. -/
lemma of_bijective
    (h : ∀ Z : HA, Function.Bijective (homotopyRightKanMap Φ LA LB η (Z := Z))) :
    IsHomotopyRightKanExtension Φ LA LB η := by
  rw [isHomotopyRightKanExtension_def]
  refine ⟨IsTerminal.ofUniqueHom
    (fun c => CostructuredArrow.homMk ((h c.left).2 c.hom).choose ?_)
    (fun c m => ?_)⟩
  · simpa only [CostructuredArrow.mk_hom_eq_self, homotopyRightKanMap_eq, Category.assoc] using
      ((h c.left).2 c.hom).choose_spec
  · apply CostructuredArrow.hom_ext
    apply (h c.left).1
    rw [homotopyRightKanMap_eq]
    simpa only [CostructuredArrow.homMk_left, CostructuredArrow.mk_hom_eq_self,
      homotopyRightKanMap_eq, Category.assoc] using
      m.w.trans ((h c.left).2 c.hom).choose_spec.symm

end IsHomotopyRightKanExtension

/-- Precomposition with the identity returns the localized candidate arrow. -/
lemma homotopyRightKanMap_id {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    homotopyRightKanMap Φ LA LB η (𝟙 (LA.obj G)) =
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η := by
  simp [homotopyRightKanMap_eq]

/-- The candidate right Kan Hom map respects composition. -/
lemma homotopyRightKanMap_comp {G : A} {F : B} (η : Φ.functor.obj G ⟶ F)
    {Y Z : HA} (g : Y ⟶ LA.obj G) (k : Z ⟶ Y) :
    homotopyRightKanMap Φ LA LB η (k ≫ g) = (Φ.localizedFunctor LA LB).map k ≫
      homotopyRightKanMap Φ LA LB η g := by
  simp [homotopyRightKanMap_eq, Category.assoc]

/-- The candidate Hom map under postcomposition of the source arrow. -/
lemma homotopyRightKanMap_postcompose {G : A} {F F' : B} (η : Φ.functor.obj G ⟶ F)
    (τ : F ⟶ F') {Z : HA} (g : Z ⟶ LA.obj G) :
    homotopyRightKanMap Φ LA LB (η ≫ τ) g = homotopyRightKanMap Φ LA LB η g ≫ LB.map τ := by
  simp [homotopyRightKanMap_eq, Category.assoc]

/-- The right Kan property is invariant under a weak-equivalent replacement of its source. -/
theorem isHomotopyRightKanExtension_postcompose_iff {G : A} {F F' : B}
    (η : Φ.functor.obj G ⟶ F) (τ : F ⟶ F') (hτ : WB τ) :
    IsHomotopyRightKanExtension Φ LA LB (η ≫ τ) ↔ IsHomotopyRightKanExtension Φ LA LB η := by
  let e := Localization.isoOfHom LB WB τ hτ
  constructor
  · intro h
    apply IsHomotopyRightKanExtension.of_bijective
    intro Z
    let E := Iso.homCongr (Iso.refl ((Φ.localizedFunctor LA LB).obj Z)) e
    apply (Equiv.comp_bijective (homotopyRightKanMap Φ LA LB η) E).mp
    have heq : E ∘ homotopyRightKanMap Φ LA LB η =
        homotopyRightKanMap Φ LA LB (η ≫ τ) := by
      funext g
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_inv,
        Category.id_comp, Localization.isoOfHom_hom]
      exact (homotopyRightKanMap_postcompose Φ LA LB η τ g).symm
    rw [heq]
    exact IsHomotopyRightKanExtension.bijective Φ LA LB h Z
  · intro h
    apply IsHomotopyRightKanExtension.of_bijective
    intro Z
    let E := Iso.homCongr (Iso.refl ((Φ.localizedFunctor LA LB).obj Z)) e
    have heq : E ∘ homotopyRightKanMap Φ LA LB η =
        homotopyRightKanMap Φ LA LB (η ≫ τ) := by
      funext g
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.refl_inv,
        Category.id_comp, Localization.isoOfHom_hom]
      exact (homotopyRightKanMap_postcompose Φ LA LB η τ g).symm
    rw [← heq]
    exact (Equiv.comp_bijective (homotopyRightKanMap Φ LA LB η) E).mpr
      (IsHomotopyRightKanExtension.bijective Φ LA LB h Z)

/-- The candidate Hom map under precomposition by a map of candidates. -/
lemma homotopyRightKanMap_precompose {G G' : A} {F : B} (η : Φ.functor.obj G ⟶ F)
    (w : G' ⟶ G) {Z : HA} (g : Z ⟶ LA.obj G') :
    homotopyRightKanMap Φ LA LB (Φ.functor.map w ≫ η) g =
      homotopyRightKanMap Φ LA LB η (g ≫ LA.map w) := by
  have hw := (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.naturality w
  simp only [Functor.comp_map] at hw
  simp only [homotopyRightKanMap_eq, LB.map_comp, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hw]

/-- The right Kan property is invariant under a weak equivalence of its candidate. -/
theorem isHomotopyRightKanExtension_precompose_iff {G G' : A} {F : B}
    (η : Φ.functor.obj G ⟶ F) (w : G' ⟶ G) (hw : WA w) :
    IsHomotopyRightKanExtension Φ LA LB (Φ.functor.map w ≫ η) ↔
      IsHomotopyRightKanExtension Φ LA LB η := by
  let e := Localization.isoOfHom LA WA w hw
  rw [isHomotopyRightKanExtension_def, isHomotopyRightKanExtension_def]
  apply Equiv.nonempty_congr (IsTerminal.equivOfIso (CostructuredArrow.isoMk e ?_))
  rw [Localization.isoOfHom_hom]
  have hw := (CatCommSq.iso Φ.functor LA LB
    (Φ.localizedFunctor LA LB)).inv.naturality w
  simp only [Functor.comp_map] at hw
  simp only [CostructuredArrow.mk_hom_eq_self, LB.map_comp]
  rw [reassoc_of% hw]

namespace IsHomotopyRightKanExtension

variable {G G' : A} {F : B} {η : Φ.functor.obj G ⟶ F} {η' : Φ.functor.obj G' ⟶ F}

/-- The canonical isomorphism between two homotopy right Kan-extension candidates. -/
def comparisonIso (h : IsHomotopyRightKanExtension Φ LA LB η)
    (h' : IsHomotopyRightKanExtension Φ LA LB η') : LA.obj G ≅ LA.obj G' where
  hom := lift Φ LA LB h'
    ((CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η)
  inv := lift Φ LA LB h
    ((CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G' ≫ LB.map η')
  hom_inv_id := by
    apply (bijective Φ LA LB h (LA.obj G)).1
    rw [homotopyRightKanMap_comp, homotopyRightKanMap_id, lift_spec,
      ← homotopyRightKanMap_eq, lift_spec]
  inv_hom_id := by
    apply (bijective Φ LA LB h' (LA.obj G')).1
    rw [homotopyRightKanMap_comp, homotopyRightKanMap_id, lift_spec,
      ← homotopyRightKanMap_eq, lift_spec]

/-- The forward comparison is compatible with the candidate arrows. -/
lemma comparisonIso_hom_comp (h : IsHomotopyRightKanExtension Φ LA LB η)
    (h' : IsHomotopyRightKanExtension Φ LA LB η') :
    (Φ.localizedFunctor LA LB).map (comparisonIso Φ LA LB h h').hom ≫
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G' ≫ LB.map η' =
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η :=
  lift_spec Φ LA LB h' _

/-- The inverse comparison is compatible with the candidate arrows. -/
lemma comparisonIso_inv_comp (h : IsHomotopyRightKanExtension Φ LA LB η)
    (h' : IsHomotopyRightKanExtension Φ LA LB η') :
    (Φ.localizedFunctor LA LB).map (comparisonIso Φ LA LB h h').inv ≫
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η =
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G' ≫ LB.map η' :=
  lift_spec Φ LA LB h _

/-- The comparison isomorphism is the unique isomorphism compatible with both candidates. -/
lemma comparisonIso_unique (h : IsHomotopyRightKanExtension Φ LA LB η)
    (h' : IsHomotopyRightKanExtension Φ LA LB η') (e : LA.obj G ≅ LA.obj G')
    (he : (Φ.localizedFunctor LA LB).map e.hom ≫
      (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G' ≫ LB.map η' =
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η) :
    e = comparisonIso Φ LA LB h h' := by
  apply Iso.ext
  apply (bijective Φ LA LB h' (LA.obj G)).1
  exact he.trans (comparisonIso_hom_comp Φ LA LB h h').symm

end IsHomotopyRightKanExtension

end Right

section Transport

universe vHA' uHA' vHB' uHB'

variable {HA' : Type uHA'} [Category.{vHA'} HA']
  {HB' : Type uHB'} [Category.{vHB'} HB']
  (Φ : LocalizerMorphism WB WA) (Ψ : LocalizerMorphism WA WB)
  (LB₁ : B ⥤ HB) [LB₁.IsLocalization WB] (LB₂ : B ⥤ HB') [LB₂.IsLocalization WB]
  (LA₁ : A ⥤ HA) [LA₁.IsLocalization WA]
  (LA₂ : A ⥤ HA') [LA₂.IsLocalization WA]

/-- The functor induced by a localizer morphism commutes with canonical localization
equivalences. -/
def localizedFunctorTransportIso :
    Φ.localizedFunctor LB₁ LA₁ ⋙ (Localization.uniq LA₁ LA₂ WA).functor ≅
      (Localization.uniq LB₁ LB₂ WB).functor ⋙ Φ.localizedFunctor LB₂ LA₂ := by
  let H₁ := Φ.localizedFunctor LB₁ LA₁
  let H₂ := Φ.localizedFunctor LB₂ LA₂
  let EA := (Localization.uniq LA₁ LA₂ WA).functor
  let EB := (Localization.uniq LB₁ LB₂ WB).functor
  let a₁ : LB₁ ⋙ (H₁ ⋙ EA) ≅ Φ.functor ⋙ LA₂ :=
    (Functor.associator LB₁ H₁ EA).symm ≪≫
      Functor.isoWhiskerRight (CatCommSq.iso Φ.functor LB₁ LA₁ H₁).symm EA ≪≫
      Functor.associator Φ.functor LA₁ EA ≪≫
      Functor.isoWhiskerLeft Φ.functor (Localization.compUniqFunctor LA₁ LA₂ WA)
  let a₂ : LB₁ ⋙ (EB ⋙ H₂) ≅ Φ.functor ⋙ LA₂ :=
    (Functor.associator LB₁ EB H₂).symm ≪≫
      Functor.isoWhiskerRight (Localization.compUniqFunctor LB₁ LB₂ WB) H₂ ≪≫
      (CatCommSq.iso Φ.functor LB₂ LA₂ H₂).symm
  letI : Localization.Lifting LB₁ WB (Φ.functor ⋙ LA₂) (H₁ ⋙ EA) := ⟨a₁⟩
  letI : Localization.Lifting LB₁ WB (Φ.functor ⋙ LA₂) (EB ⋙ H₂) := ⟨a₂⟩
  -- Expose the local abbreviations before applying the lifting API.
  change H₁ ⋙ EA ≅ EB ⋙ H₂
  exact Localization.liftNatIso LB₁ WB (Φ.functor ⋙ LA₂) (Φ.functor ⋙ LA₂)
    (H₁ ⋙ EA) (EB ⋙ H₂) (Iso.refl _)

/-- The forward component of the localized-functor transport isomorphism. -/
lemma localizedFunctorTransportIso_hom_app (X : B) :
    (localizedFunctorTransportIso Φ LB₁ LB₂ LA₁ LA₂).hom.app (LB₁.obj X) =
      (Localization.uniq LA₁ LA₂ WA).functor.map
          ((CatCommSq.iso Φ.functor LB₁ LA₁ (Φ.localizedFunctor LB₁ LA₁)).inv.app X) ≫
        (Localization.compUniqFunctor LA₁ LA₂ WA).hom.app (Φ.functor.obj X) ≫
        (CatCommSq.iso Φ.functor LB₂ LA₂ (Φ.localizedFunctor LB₂ LA₂)).hom.app X ≫
        (Φ.localizedFunctor LB₂ LA₂).map
          ((Localization.compUniqFunctor LB₁ LB₂ WB).inv.app X) := by
  simp [localizedFunctorTransportIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Category.assoc]

/-- The inverse component of the localized-functor transport isomorphism. -/
lemma localizedFunctorTransportIso_inv_app (X : B) :
    (localizedFunctorTransportIso Φ LB₁ LB₂ LA₁ LA₂).inv.app (LB₁.obj X) =
      (Φ.localizedFunctor LB₂ LA₂).map
          ((Localization.compUniqFunctor LB₁ LB₂ WB).hom.app X) ≫
        (CatCommSq.iso Φ.functor LB₂ LA₂ (Φ.localizedFunctor LB₂ LA₂)).inv.app X ≫
        (Localization.compUniqFunctor LA₁ LA₂ WA).inv.app (Φ.functor.obj X) ≫
        (Localization.uniq LA₁ LA₂ WA).functor.map
          ((CatCommSq.iso Φ.functor LB₁ LA₁ (Φ.localizedFunctor LB₁ LA₁)).hom.app X) := by
  rw [← cancel_mono ((localizedFunctorTransportIso Φ LB₁ LB₂ LA₁ LA₂).hom.app (LB₁.obj X)),
    Iso.inv_hom_id_app, localizedFunctorTransportIso_hom_app]
  cat_disch

/-- Transport the source of a left Kan Hom map along localization equivalences. -/
def homotopyLeftKanObjHomEquiv {G : B} (Y : HB') :
    (LB₁.obj G ⟶ (Localization.uniq LB₁ LB₂ WB).inverse.obj Y) ≃ (LB₂.obj G ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LB₁ LB₂ WB).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor LB₁ LB₂ WB).app G)
      ((Localization.uniq LB₁ LB₂ WB).counitIso.app Y))

/-- Transport the target of a left Kan Hom map along localization equivalences. -/
def homotopyLeftKanDiagramHomEquiv {F : A} (Y : HB') :
    (LA₁.obj F ⟶ (Φ.localizedFunctor LB₁ LA₁).obj
      ((Localization.uniq LB₁ LB₂ WB).inverse.obj Y)) ≃
    (LA₂.obj F ⟶ (Φ.localizedFunctor LB₂ LA₂).obj Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LA₁ LA₂ WA).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor LA₁ LA₂ WA).app F)
      ((localizedFunctorTransportIso Φ LB₁ LB₂ LA₁ LA₂).app
          ((Localization.uniq LB₁ LB₂ WB).inverse.obj Y) ≪≫
        (Φ.localizedFunctor LB₂ LA₂).mapIso
          ((Localization.uniq LB₁ LB₂ WB).counitIso.app Y)))

/-- The explicit square transporting a left Kan Hom map to another pair of localizations. -/
lemma homotopyLeftKanMap_transport {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) (Y : HB')
    (g : LB₁.obj G ⟶ (Localization.uniq LB₁ LB₂ WB).inverse.obj Y) :
    homotopyLeftKanMap Φ LB₂ LA₂ η (homotopyLeftKanObjHomEquiv LB₁ LB₂ Y g) =
      homotopyLeftKanDiagramHomEquiv Φ LB₁ LB₂ LA₁ LA₂ Y
        (homotopyLeftKanMap Φ LB₁ LA₁ η g) := by
  simp only [homotopyLeftKanObjHomEquiv, homotopyLeftKanDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyLeftKanMap_eq, Iso.trans_hom, Functor.map_comp, Iso.app_hom,
    Functor.mapIso_hom, Category.assoc]
  have hg := (localizedFunctorTransportIso Φ LB₁ LB₂ LA₁ LA₂).hom.naturality g
  simp only [Functor.comp_map] at hg
  rw [reassoc_of% hg, localizedFunctorTransportIso_hom_app]
  have hfac {Z : HA'}
      (h : (Localization.uniq LA₁ LA₂ WA).functor.obj
        (LA₁.obj (Φ.functor.obj G)) ⟶ Z) :
      (Localization.uniq LA₁ LA₂ WA).functor.map
          ((CatCommSq.iso Φ.functor LB₁ LA₁ (Φ.localizedFunctor LB₁ LA₁)).hom.app G) ≫
        (Localization.uniq LA₁ LA₂ WA).functor.map
          ((CatCommSq.iso Φ.functor LB₁ LA₁ (Φ.localizedFunctor LB₁ LA₁)).inv.app G) ≫
        h = h := by
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [hfac]
  rw [reassoc_of% (Localization.compUniqFunctor LA₁ LA₂ WA).hom.naturality η]
  simp

/-- Transport the source of a right Kan Hom map along localization equivalences. -/
def homotopyRightKanObjHomEquiv {G : A} (Y : HA') :
    ((Localization.uniq LA₁ LA₂ WA).inverse.obj Y ⟶ LA₁.obj G) ≃ (Y ⟶ LA₂.obj G) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LA₁ LA₂ WA).functor).homEquiv.trans
    (Iso.homCongr ((Localization.uniq LA₁ LA₂ WA).counitIso.app Y)
      ((Localization.compUniqFunctor LA₁ LA₂ WA).app G))

/-- Transport the target of a right Kan Hom map along localization equivalences. -/
def homotopyRightKanDiagramHomEquiv {F : B} (Y : HA') :
    ((Ψ.localizedFunctor LA₁ LB₁).obj
      ((Localization.uniq LA₁ LA₂ WA).inverse.obj Y) ⟶ LB₁.obj F) ≃
    ((Ψ.localizedFunctor LA₂ LB₂).obj Y ⟶ LB₂.obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LB₁ LB₂ WB).functor).homEquiv.trans
    (Iso.homCongr
      ((localizedFunctorTransportIso Ψ LA₁ LA₂ LB₁ LB₂).app
          ((Localization.uniq LA₁ LA₂ WA).inverse.obj Y) ≪≫
        (Ψ.localizedFunctor LA₂ LB₂).mapIso
          ((Localization.uniq LA₁ LA₂ WA).counitIso.app Y))
      ((Localization.compUniqFunctor LB₁ LB₂ WB).app F))

/-- The explicit square transporting a right Kan Hom map to another pair of localizations. -/
lemma homotopyRightKanMap_transport {G : A} {F : B} (η : Ψ.functor.obj G ⟶ F) (Y : HA')
    (g : (Localization.uniq LA₁ LA₂ WA).inverse.obj Y ⟶ LA₁.obj G) :
    homotopyRightKanMap Ψ LA₂ LB₂ η (homotopyRightKanObjHomEquiv LA₁ LA₂ Y g) =
      homotopyRightKanDiagramHomEquiv Ψ LB₁ LB₂ LA₁ LA₂ Y
        (homotopyRightKanMap Ψ LA₁ LB₁ η g) := by
  simp only [homotopyRightKanObjHomEquiv, homotopyRightKanDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyRightKanMap_eq, Iso.trans_inv, Functor.map_comp, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_inv, Category.assoc]
  have hg := (localizedFunctorTransportIso Ψ LA₁ LA₂ LB₁ LB₂).inv.naturality g
  simp only [Functor.comp_map] at hg
  rw [← reassoc_of% hg, localizedFunctorTransportIso_inv_app]
  have hfac {Z : HB'}
      (h : (Localization.uniq LB₁ LB₂ WB).functor.obj
        (LB₁.obj (Ψ.functor.obj G)) ⟶ Z) :
      (Localization.uniq LB₁ LB₂ WB).functor.map
          ((CatCommSq.iso Ψ.functor LA₁ LB₁ (Ψ.localizedFunctor LA₁ LB₁)).hom.app G) ≫
        (Localization.uniq LB₁ LB₂ WB).functor.map
          ((CatCommSq.iso Ψ.functor LA₁ LB₁ (Ψ.localizedFunctor LA₁ LB₁)).inv.app G) ≫
        h = h := by
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [hfac]
  have hη := (Localization.compUniqFunctor LB₁ LB₂ WB).hom.naturality η
  simp only [Functor.comp_map] at hη
  rw [hη]
  simp

/-- The left Kan universal property transports to any other choices of localization. -/
theorem IsHomotopyLeftKanExtension.transport {F : A} {G : B} {η : F ⟶ Φ.functor.obj G}
    (h : IsHomotopyLeftKanExtension Φ LB₁ LA₁ η) :
    IsHomotopyLeftKanExtension Φ LB₂ LA₂ η := by
  apply IsHomotopyLeftKanExtension.of_bijective
  intro Y
  let e := homotopyLeftKanObjHomEquiv (WB := WB) LB₁ LB₂ (G := G) Y
  let eJ := homotopyLeftKanDiagramHomEquiv Φ LB₁ LB₂ LA₁ LA₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyLeftKanMap Φ LB₂ LA₂ η)).mp ?_
  have heq : homotopyLeftKanMap Φ LB₂ LA₂ η ∘ e =
      eJ ∘ homotopyLeftKanMap Φ LB₁ LA₁ η (Z :=
        (Localization.uniq LB₁ LB₂ WB).inverse.obj Y) := by
    funext g
    exact homotopyLeftKanMap_transport Φ LB₁ LB₂ LA₁ LA₂ η Y g
  rw [heq]
  exact eJ.bijective.comp (IsHomotopyLeftKanExtension.bijective Φ LB₁ LA₁ h _)

/-- The homotopy left Kan property is independent of both localization choices. -/
theorem isHomotopyLeftKanExtension_iff {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB₁ LA₁ η ↔ IsHomotopyLeftKanExtension Φ LB₂ LA₂ η :=
  ⟨fun h => IsHomotopyLeftKanExtension.transport Φ LB₁ LB₂ LA₁ LA₂ h,
    fun h => IsHomotopyLeftKanExtension.transport Φ LB₂ LB₁ LA₂ LA₁ h⟩

/-- The right Kan universal property transports to any other choices of localization. -/
theorem IsHomotopyRightKanExtension.transport {G : A} {F : B} {η : Ψ.functor.obj G ⟶ F}
    (h : IsHomotopyRightKanExtension Ψ LA₁ LB₁ η) :
    IsHomotopyRightKanExtension Ψ LA₂ LB₂ η := by
  apply IsHomotopyRightKanExtension.of_bijective
  intro Y
  let e := homotopyRightKanObjHomEquiv (WA := WA) LA₁ LA₂ (G := G) Y
  let eJ := homotopyRightKanDiagramHomEquiv Ψ LB₁ LB₂ LA₁ LA₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyRightKanMap Ψ LA₂ LB₂ η)).mp ?_
  have heq : homotopyRightKanMap Ψ LA₂ LB₂ η ∘ e =
      eJ ∘ homotopyRightKanMap Ψ LA₁ LB₁ η (Z :=
        (Localization.uniq LA₁ LA₂ WA).inverse.obj Y) := by
    funext g
    exact homotopyRightKanMap_transport Ψ LB₁ LB₂ LA₁ LA₂ η Y g
  rw [heq]
  exact eJ.bijective.comp (IsHomotopyRightKanExtension.bijective Ψ LA₁ LB₁ h _)

/-- The homotopy right Kan property is independent of both localization choices. -/
theorem isHomotopyRightKanExtension_iff {G : A} {F : B} (η : Ψ.functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension Ψ LA₁ LB₁ η ↔ IsHomotopyRightKanExtension Ψ LA₂ LB₂ η :=
  ⟨fun h => IsHomotopyRightKanExtension.transport Ψ LB₁ LB₂ LA₁ LA₂ h,
    fun h => IsHomotopyRightKanExtension.transport Ψ LB₂ LB₁ LA₂ LA₁ h⟩

end Transport

section Derived

section Left

variable (Φ : LocalizerMorphism WB WA) (LB : B ⥤ HB) [LB.IsLocalization WB]
  (LA : A ⥤ HA) [LA.IsLocalization WA]
  {K : A ⥤ B} (adj : K ⊣ Φ.functor) {LK : HA ⥤ HB} (α : LA ⋙ LK ⟶ K ⋙ LB)

/-- The comparison from a left derived functor to a candidate left Kan extension. -/
def derivedLeftKanComparison {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    LK.obj (LA.obj F) ⟶ LB.obj G :=
  α.app F ≫ LB.map ((adj.homEquiv F G).symm η)

omit [LB.IsLocalization WB] [LA.IsLocalization WA] in
/-- The defining equation for the left derived Kan comparison. -/
lemma derivedLeftKanComparison_eq {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    derivedLeftKanComparison Φ LB LA adj α η = α.app F ≫
      LB.map ((adj.homEquiv F G).symm η) := (rfl)

omit [LB.IsLocalization WB] [LA.IsLocalization WA] in
/-- Naturality of the left derived Kan comparison under source replacement. -/
lemma derivedLeftKanComparison_precompose {F F' : A} {G : B} (τ : F' ⟶ F)
    (η : F ⟶ Φ.functor.obj G) :
    LK.map (LA.map τ) ≫ derivedLeftKanComparison Φ LB LA adj α η =
      derivedLeftKanComparison Φ LB LA adj α (τ ≫ η) := by
  simp only [derivedLeftKanComparison_eq]
  have hnat := α.naturality τ
  simp only [Functor.comp_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← LB.map_comp,
    adj.homEquiv_naturality_left_symm]

variable (dadj : LK ⊣ Φ.localizedFunctor LB LA)
variable (hunit : ∀ F : A, dadj.unit.app (LA.obj F) ≫
  (Φ.localizedFunctor LB LA).map (α.app F) = LA.map (adj.unit.app F) ≫
    (CatCommSq.iso Φ.functor LB LA (Φ.localizedFunctor LB LA)).hom.app (K.obj F))

include hunit

/-- The derived adjunction sends the left derived comparison to the localized candidate arrow. -/
lemma homEquiv_derivedLeftKanComparison {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    dadj.homEquiv (LA.obj F) (LB.obj G) (derivedLeftKanComparison Φ LB LA adj α η) =
      LA.map η ≫ (CatCommSq.iso Φ.functor LB LA
        (Φ.localizedFunctor LB LA)).hom.app G := by
  rw [Adjunction.homEquiv_unit]
  simp only [derivedLeftKanComparison_eq, Functor.map_comp, ← Category.assoc]
  rw [hunit F, Category.assoc]
  have hfac := (CatCommSq.iso Φ.functor LB LA
    (Φ.localizedFunctor LB LA)).hom.naturality ((adj.homEquiv F G).symm η)
  simp only [Functor.comp_map] at hfac
  rw [← hfac]
  have hq : adj.unit.app F ≫ Φ.functor.map ((adj.homEquiv F G).symm η) = η :=
    (adj.homEquiv_unit F G ((adj.homEquiv F G).symm η)).symm.trans
      ((adj.homEquiv F G).apply_symm_apply η)
  rw [← LA.map_comp_assoc, hq]

/-- Transporting a postcomposite of the left comparison through the derived adjunction. -/
lemma homEquiv_derivedLeftKanComparison_comp {F : A} {G : B} (η : F ⟶ Φ.functor.obj G)
    {Z : HB} (g : LB.obj G ⟶ Z) :
    dadj.homEquiv (LA.obj F) Z (derivedLeftKanComparison Φ LB LA adj α η ≫ g) =
      homotopyLeftKanMap Φ LB LA η g := by
  rw [dadj.homEquiv_naturality_right, homEquiv_derivedLeftKanComparison Φ LB LA adj α dadj hunit]
  simpa only [Category.assoc] using (homotopyLeftKanMap_eq Φ LB LA η g).symm

/-- Precomposition with the left comparison is bijective exactly when the candidate Hom map is. -/
lemma bijective_comp_derivedLeftKanComparison_iff {F : A} {G : B} (η : F ⟶ Φ.functor.obj G)
    (Z : HB) :
    Function.Bijective (fun g : LB.obj G ⟶ Z ↦ derivedLeftKanComparison Φ LB LA adj α η ≫ g) ↔
      Function.Bijective (homotopyLeftKanMap Φ LB LA η (Z := Z)) := by
  let e := dadj.homEquiv (LA.obj F) Z
  have heq : homotopyLeftKanMap Φ LB LA η (Z := Z) =
      e ∘ (fun g : LB.obj G ⟶ Z ↦ derivedLeftKanComparison Φ LB LA adj α η ≫ g) := by
    funext g
    exact (homEquiv_derivedLeftKanComparison_comp Φ LB LA adj α dadj hunit η g).symm
  rw [heq]
  exact (Equiv.comp_bijective _ e).symm

/-- A candidate exhibits a homotopy left Kan extension exactly when its derived comparison is
invertible. -/
theorem isHomotopyLeftKanExtension_iff_isIso_derivedLeftKanComparison
    [_hLK : LK.IsLeftDerivedFunctor α WA] {F : A} {G : B} (η : F ⟶ Φ.functor.obj G) :
    IsHomotopyLeftKanExtension Φ LB LA η ↔
      IsIso (derivedLeftKanComparison Φ LB LA adj α η) := by
  rw [isIso_iff_coyoneda_map_bijective]
  constructor
  · intro h Z
    exact (bijective_comp_derivedLeftKanComparison_iff Φ LB LA adj α dadj hunit η Z).2
      (IsHomotopyLeftKanExtension.bijective Φ LB LA h Z)
  · intro h
    apply IsHomotopyLeftKanExtension.of_bijective
    intro Z
    exact (bijective_comp_derivedLeftKanComparison_iff Φ LB LA adj α dadj hunit η Z).1 (h Z)

end Left

section Right

variable (Φ : LocalizerMorphism WA WB) (LA : A ⥤ HA) [LA.IsLocalization WA]
  (LB : B ⥤ HB) [LB.IsLocalization WB]
  {K : B ⥤ A} (adj : Φ.functor ⊣ K) {RK : HB ⥤ HA} (β : K ⋙ LA ⟶ LB ⋙ RK)

/-- The comparison from a candidate right Kan extension to a right derived functor. -/
def derivedRightKanComparison {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    LA.obj G ⟶ RK.obj (LB.obj F) :=
  LA.map (adj.homEquiv G F η) ≫ β.app F

omit [LA.IsLocalization WA] [LB.IsLocalization WB] in
/-- The defining equation for the right derived Kan comparison. -/
lemma derivedRightKanComparison_eq {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    derivedRightKanComparison Φ LA LB adj β η = LA.map (adj.homEquiv G F η) ≫ β.app F := (rfl)

omit [LA.IsLocalization WA] [LB.IsLocalization WB] in
/-- Naturality of the right derived Kan comparison under source replacement. -/
lemma derivedRightKanComparison_postcompose {G : A} {F F' : B} (η : Φ.functor.obj G ⟶ F)
    (τ : F ⟶ F') :
    derivedRightKanComparison Φ LA LB adj β η ≫ RK.map (LB.map τ) =
      derivedRightKanComparison Φ LA LB adj β (η ≫ τ) := by
  simp only [derivedRightKanComparison_eq]
  have hnat := β.naturality τ
  simp only [Functor.comp_map] at hnat
  rw [Category.assoc, ← hnat, ← LA.map_comp_assoc, adj.homEquiv_naturality_right]

variable (dadj : Φ.localizedFunctor LA LB ⊣ RK)
variable (hcomp : ∀ F : B, (Φ.localizedFunctor LA LB).map (β.app F) ≫
  dadj.counit.app (LB.obj F) =
    (CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app (K.obj F) ≫
      LB.map (adj.counit.app F))

include hcomp

/-- The derived adjunction sends the localized candidate arrow to the right derived comparison. -/
lemma homEquiv_derivedRightKanComparison {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    dadj.homEquiv (LA.obj G) (LB.obj F)
      ((CatCommSq.iso Φ.functor LA LB (Φ.localizedFunctor LA LB)).inv.app G ≫ LB.map η) =
      derivedRightKanComparison Φ LA LB adj β η := by
  apply (dadj.homEquiv _ _).symm.injective
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit,
    derivedRightKanComparison_eq, Functor.map_comp, Category.assoc]
  rw [hcomp F]
  have hfac := (CatCommSq.iso Φ.functor LA LB
    (Φ.localizedFunctor LA LB)).inv.naturality (adj.homEquiv G F η)
  simp only [Functor.comp_map] at hfac
  rw [reassoc_of% hfac, ← LB.map_comp]
  have hq : Φ.functor.map (adj.homEquiv G F η) ≫ adj.counit.app F = η :=
    (adj.homEquiv_counit G F (adj.homEquiv G F η)).symm.trans
      ((adj.homEquiv G F).symm_apply_apply η)
  rw [hq]

/-- Transporting the right candidate Hom map through the derived adjunction. -/
lemma homEquiv_homotopyRightKanMap {G : A} {F : B} (η : Φ.functor.obj G ⟶ F)
    {Z : HA} (g : Z ⟶ LA.obj G) :
    dadj.homEquiv Z (LB.obj F) (homotopyRightKanMap Φ LA LB η g) =
      g ≫ derivedRightKanComparison Φ LA LB adj β η := by
  rw [homotopyRightKanMap_eq, dadj.homEquiv_naturality_left,
    homEquiv_derivedRightKanComparison Φ LA LB adj β dadj hcomp]

/-- Postcomposition with the right comparison is bijective exactly when the candidate Hom map is. -/
lemma bijective_comp_derivedRightKanComparison_iff {G : A} {F : B} (η : Φ.functor.obj G ⟶ F)
    (Z : HA) :
    Function.Bijective (fun g : Z ⟶ LA.obj G ↦ g ≫ derivedRightKanComparison Φ LA LB adj β η) ↔
      Function.Bijective (homotopyRightKanMap Φ LA LB η (Z := Z)) := by
  let e := dadj.homEquiv Z (LB.obj F)
  have heq : (fun g : Z ⟶ LA.obj G ↦ g ≫ derivedRightKanComparison Φ LA LB adj β η) =
      e ∘ (homotopyRightKanMap Φ LA LB η (Z := Z)) := by
    funext g
    exact (homEquiv_homotopyRightKanMap Φ LA LB adj β dadj hcomp η g).symm
  rw [heq]
  exact Equiv.comp_bijective _ e

/-- A candidate exhibits a homotopy right Kan extension exactly when its derived comparison is
invertible. -/
theorem isHomotopyRightKanExtension_iff_isIso_derivedRightKanComparison
    [_hRK : RK.IsRightDerivedFunctor β WB] {G : A} {F : B} (η : Φ.functor.obj G ⟶ F) :
    IsHomotopyRightKanExtension Φ LA LB η ↔
      IsIso (derivedRightKanComparison Φ LA LB adj β η) := by
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · intro h Z
    exact (bijective_comp_derivedRightKanComparison_iff Φ LA LB adj β dadj hcomp η Z).2
      (IsHomotopyRightKanExtension.bijective Φ LA LB h Z)
  · intro h
    apply IsHomotopyRightKanExtension.of_bijective
    intro Z
    exact (bijective_comp_derivedRightKanComparison_iff Φ LA LB adj β dadj hcomp η Z).1 (h Z)

end Right

end Derived

end CategoryTheory.Localization
