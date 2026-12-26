/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.DirectG

/-!
# Full-index cutoffs with coherent strict data

A full-index cutoff is obtained by composing the original diagram with `min · m`. This avoids
all dependent alternatives in its objects and transitions, and leaves every generator unchanged.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wJ w v u

variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}

/-- One stage of a full-index cutoff. -/
@[expose, implicit_reducible]
noncomputable def prefixObj (d : SubcellDiagram h) (m k : J) : C := d.F.obj (min k m)

/-- One transition of a full-index cutoff. -/
@[expose, implicit_reducible]
noncomputable def prefixMap (d : SubcellDiagram h) (m : J) {k l : J} (φ : k ⟶ l) :
    prefixObj d m k ⟶ prefixObj d m l :=
  d.F.map (homOfLE (min_le_min (leOfHom φ) le_rfl))

/-- The identification of a stage below the cutoff with the original stage. -/
@[expose, implicit_reducible]
noncomputable def prefixObjIsoOfLe (d : SubcellDiagram h) {m k : J} (hk : k ≤ m) :
    prefixObj d m k ≅ d.F.obj k := eqToIso (congrArg d.F.obj (min_eq_left hk))

/-- The identification of a stage above the cutoff with the cutoff stage. -/
@[expose, implicit_reducible]
noncomputable def prefixObjIsoOfGe (d : SubcellDiagram h) {m k : J} (hk : m ≤ k) :
    prefixObj d m k ≅ d.F.obj m := eqToIso (congrArg d.F.obj (min_eq_right hk))

lemma prefixObjIsoOfGe_self (d : SubcellDiagram h) (m : J) :
    prefixObjIsoOfGe d (le_refl m) = prefixObjIsoOfLe d (le_refl m) := by rfl

lemma prefixMap_eq_of_le (d : SubcellDiagram h) (m : J) {k l : J} (φ : k ⟶ l)
    (hk : k ≤ m) (hl : l ≤ m) : prefixMap d m φ =
      (prefixObjIsoOfLe d hk).hom ≫ d.F.map φ ≫ (prefixObjIsoOfLe d hl).inv := by
  dsimp [prefixMap, prefixObjIsoOfLe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_left hk),
    ← eqToHom_map d.F (min_eq_left hl).symm, ← d.F.map_comp, ← d.F.map_comp]
  apply congrArg d.F.map
  subsingleton

lemma prefixMap_eq_of_ge (d : SubcellDiagram h) (m : J) {k l : J} (φ : k ⟶ l)
    (hk : m ≤ k) (hl : m ≤ l) : prefixMap d m φ =
      (prefixObjIsoOfGe d hk).hom ≫ (prefixObjIsoOfGe d hl).inv := by
  dsimp [prefixMap, prefixObjIsoOfGe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_right hk),
    ← eqToHom_map d.F (min_eq_right hl).symm, ← d.F.map_comp]
  apply congrArg d.F.map
  subsingleton

lemma prefixMap_eq_of_le_of_ge (d : SubcellDiagram h) (m : J) {k l : J} (φ : k ⟶ l)
    (hk : k ≤ m) (hl : m ≤ l) : prefixMap d m φ =
      (prefixObjIsoOfLe d hk).hom ≫ d.F.map (homOfLE hk) ≫
        (prefixObjIsoOfGe d hl).inv := by
  dsimp [prefixMap, prefixObjIsoOfLe, prefixObjIsoOfGe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_left hk),
    ← eqToHom_map d.F (min_eq_right hl).symm, ← d.F.map_comp, ← d.F.map_comp]
  apply congrArg d.F.map
  subsingleton

/-- The full-index cutoff as a diagram. -/
@[expose, implicit_reducible]
noncomputable def prefixDiagram (d : SubcellDiagram h) (m : J) : J ⥤ C where
  obj := prefixObj d m
  map := prefixMap d m
  map_id k := by
    change d.F.map _ = 𝟙 _
    rw [show homOfLE (min_le_min (leOfHom (𝟙 k)) le_rfl) = 𝟙 _ from
      Subsingleton.elim _ _]
    exact d.F.map_id _
  map_comp {k l n} φ ψ := by
    change d.F.map _ = d.F.map _ ≫ d.F.map _
    rw [← d.F.map_comp]
    apply congrArg d.F.map
    subsingleton

@[simp] lemma prefixDiagram_obj (d : SubcellDiagram h) (m k : J) :
    (prefixDiagram d m).obj k = prefixObj d m k := rfl

@[simp] lemma prefixDiagram_map (d : SubcellDiagram h) (m : J) {k l : J} (φ : k ⟶ l) :
    (prefixDiagram d m).map φ = prefixMap d m φ := rfl

/-- The comparison from a cutoff stage to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def prefixToOriginalApp (d : SubcellDiagram h) (m k : J) :
    prefixObj d m k ⟶ h.F.obj k :=
  d.toOriginal.app (min k m) ≫ h.F.map (homOfLE (min_le_left k m))

lemma prefixToOriginalApp_of_le (d : SubcellDiagram h) {m k : J} (hk : k ≤ m) :
    prefixToOriginalApp d m k = (prefixObjIsoOfLe d hk).hom ≫ d.toOriginal.app k := by
  dsimp [prefixToOriginalApp, prefixObjIsoOfLe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_left hk), d.toOriginal.naturality]
  apply congrArg (fun q ↦ d.toOriginal.app (min k m) ≫ q)
  congr 1

lemma prefixToOriginalApp_of_ge (d : SubcellDiagram h) {m k : J} (hk : m ≤ k) :
    prefixToOriginalApp d m k = (prefixObjIsoOfGe d hk).hom ≫ d.toOriginal.app m ≫
      h.F.map (homOfLE hk) := by
  dsimp [prefixToOriginalApp, prefixObjIsoOfGe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_right hk),
    ← Category.assoc (d.F.map _), d.toOriginal.naturality]
  simp only [Category.assoc, ← h.F.map_comp]
  apply congrArg (fun q ↦ d.toOriginal.app (min k m) ≫ q)
  congr 1

/-- The comparison from a full-index cutoff to the original presentation. -/
@[expose, implicit_reducible]
noncomputable def prefixToOriginal (d : SubcellDiagram h) (m : J) : prefixDiagram d m ⟶ h.F where
  app := prefixToOriginalApp d m
  naturality k l φ := by
    change d.F.map _ ≫ (d.toOriginal.app _ ≫ h.F.map _) =
      (d.toOriginal.app _ ≫ h.F.map _) ≫ h.F.map φ
    rw [← Category.assoc (d.F.map _), d.toOriginal.naturality]
    simp only [Category.assoc, ← h.F.map_comp]
    apply congrArg (fun q ↦ d.toOriginal.app (min k m) ≫ q)
    congr 1

/-- The cocone leg from a cutoff stage to the cutoff stage at `m`. -/
@[expose, implicit_reducible]
noncomputable def prefixInclApp (d : SubcellDiagram h) (m k : J) :
    prefixObj d m k ⟶ d.F.obj m :=
  d.F.map (homOfLE (min_le_right k m))

lemma prefixInclApp_of_le (d : SubcellDiagram h) {m k : J} (hk : k ≤ m) :
    prefixInclApp d m k = (prefixObjIsoOfLe d hk).hom ≫ d.F.map (homOfLE hk) := by
  dsimp [prefixInclApp, prefixObjIsoOfLe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_left hk), ← d.F.map_comp]
  apply congrArg d.F.map
  subsingleton

lemma prefixInclApp_of_ge (d : SubcellDiagram h) {m k : J} (hk : m ≤ k) :
    prefixInclApp d m k = (prefixObjIsoOfGe d hk).hom := by
  dsimp [prefixInclApp, prefixObjIsoOfGe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_right hk)]
  apply congrArg d.F.map
  subsingleton

/-- The cocone on a full-index cutoff with point at stage `m`. -/
@[expose, implicit_reducible]
noncomputable def prefixIncl (d : SubcellDiagram h) (m : J) :
    prefixDiagram d m ⟶ (Functor.const J).obj (d.F.obj m) where
  app := prefixInclApp d m
  naturality k l φ := by
    change d.F.map _ ≫ d.F.map _ = d.F.map _ ≫ 𝟙 _
    rw [Category.comp_id, ← d.F.map_comp]
    apply congrArg d.F.map
    subsingleton

/-- A cocone on a full-index cutoff is evaluated at `m` to obtain its descent. -/
noncomputable def prefixDesc (d : SubcellDiagram h) (m : J)
    (s : Cocone (prefixDiagram d m)) : d.F.obj m ⟶ s.pt :=
  (prefixObjIsoOfLe d (le_refl m)).inv ≫ s.ι.app m

lemma prefixDesc_fac_of_le (d : SubcellDiagram h) (m : J)
    (s : Cocone (prefixDiagram d m)) {k : J} (hk : k ≤ m) :
    prefixInclApp d m k ≫ prefixDesc d m s = s.ι.app k := by
  have hn : prefixMap d m (homOfLE hk) ≫ s.ι.app m = s.ι.app k := by
    simpa [prefixDiagram_map] using s.ι.naturality (homOfLE hk)
  rw [prefixInclApp_of_le d hk, prefixDesc]
  rw [prefixMap_eq_of_le d m (homOfLE hk) hk (le_refl m)] at hn
  simpa [Category.assoc] using hn

lemma prefixDesc_fac_of_not_le (d : SubcellDiagram h) (m : J)
    (s : Cocone (prefixDiagram d m)) {k : J} (hk : ¬k ≤ m) :
    prefixInclApp d m k ≫ prefixDesc d m s = s.ι.app k := by
  have hmk : m ≤ k := le_of_not_ge hk
  have hn : prefixMap d m (homOfLE hmk) ≫ s.ι.app k = s.ι.app m := by
    simpa [prefixDiagram_map] using s.ι.naturality (homOfLE hmk)
  rw [prefixInclApp_of_ge d hmk, prefixDesc]
  rw [prefixMap_eq_of_ge d m (homOfLE hmk) (le_refl m) hmk] at hn
  rw [← hn]
  simp [prefixObjIsoOfGe_self, Category.assoc]

lemma prefixDesc_fac (d : SubcellDiagram h) (m : J)
    (s : Cocone (prefixDiagram d m)) (k : J) :
    prefixInclApp d m k ≫ prefixDesc d m s = s.ι.app k := by
  by_cases hk : k ≤ m
  · exact prefixDesc_fac_of_le d m s hk
  · exact prefixDesc_fac_of_not_le d m s hk

lemma prefixDesc_uniq (d : SubcellDiagram h) (m : J)
    (s : Cocone (prefixDiagram d m)) (q : d.F.obj m ⟶ s.pt)
    (hq : ∀ k, prefixInclApp d m k ≫ q = s.ι.app k) : q = prefixDesc d m s := by
  let e := prefixObjIsoOfLe d (le_refl m)
  calc
    q = e.inv ≫ e.hom ≫ q := by simp
    _ = e.inv ≫ (prefixInclApp d m m ≫ q) := by rw [prefixInclApp_of_le d (le_refl m)]; simp
    _ = e.inv ≫ s.ι.app m := by rw [hq m]
    _ = prefixDesc d m s := rfl

/-- The full-index cutoff has the expected colimit cocone. -/
noncomputable def prefixIsColimit (d : SubcellDiagram h) (m : J) :
    IsColimit (Cocone.mk (d.F.obj m) (prefixIncl d m)) where
  desc := prefixDesc d m
  fac := prefixDesc_fac d m
  uniq := prefixDesc_uniq d m

/-- Below `m`, a restricted cutoff is naturally isomorphic to the original restricted diagram. -/
noncomputable def prefixRestrictionIso (d : SubcellDiagram h) {k m : J} (hkm : k ≤ m) :
    (Set.principalSegIio k).monotone.functor ⋙ d.F ≅
      (Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m :=
  NatIso.ofComponents
    (fun i ↦ (prefixObjIsoOfLe d ((le_of_lt i.property).trans hkm)).symm)
    (fun {i j} φ ↦ by
      have hi : i.val ≤ m := (le_of_lt i.property).trans hkm
      have hj : j.val ≤ m := (le_of_lt j.property).trans hkm
      change d.F.map (homOfLE (leOfHom φ)) ≫ (prefixObjIsoOfLe d hj).inv =
        (prefixObjIsoOfLe d hi).inv ≫ prefixMap d m (homOfLE (leOfHom φ))
      rw [prefixMap_eq_of_le d m (homOfLE (leOfHom φ)) hi hj]
      simp)

/-- The restricted cocone isomorphism below `m`. -/
noncomputable def prefixRestrictionCoconeIso (d : SubcellDiagram h) {k m : J} (hkm : k ≤ m) :
    (Cocone.precompose (prefixRestrictionIso d hkm).inv).obj
      ((Set.principalSegIio k).cocone d.F) ≅
      (Set.principalSegIio k).cocone (prefixDiagram d m) :=
  Cocone.ext (prefixObjIsoOfLe d hkm).symm (fun i ↦ by
    have hi : i.val ≤ m := (le_of_lt i.property).trans hkm
    change ((prefixObjIsoOfLe d hi).hom ≫ d.F.map (homOfLE i.property.le)) ≫
      (prefixObjIsoOfLe d hkm).inv = prefixMap d m (homOfLE i.property.le)
    rw [prefixMap_eq_of_le d m (homOfLE i.property.le) hi hkm, Category.assoc])

/-- Continuity of a full-index cutoff at a limit not above its cutoff stage. -/
noncomputable def prefixIsColimitAtLimitOfLe (d : SubcellDiagram h) {k m : J}
    (hk : Order.IsSuccLimit k) (hkm : k ≤ m) :
    IsColimit ((Set.principalSegIio k).cocone (prefixDiagram d m)) :=
  (IsColimit.equivOfNatIsoOfIso (prefixRestrictionIso d hkm) _ _
    (prefixRestrictionCoconeIso d hkm)).toFun (d.F.isColimitOfIsWellOrderContinuous k hk)

/-- Descent for a restricted cutoff after the cutoff stage. -/
noncomputable def prefixAfterDesc (d : SubcellDiagram h) {k m : J} (hmk : m < k)
    (s : Cocone ((Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m)) :
    ((Set.principalSegIio k).cocone (prefixDiagram d m)).pt ⟶ s.pt :=
  (prefixObjIsoOfGe d hmk.le).hom ≫ (prefixObjIsoOfLe d (le_refl m)).inv ≫
    s.ι.app ⟨m, hmk⟩

lemma prefixAfterDesc_fac_of_le (d : SubcellDiagram h) {k m : J} (hmk : m < k)
    (s : Cocone ((Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m))
    (i : Set.Iio k) (hi : i.val ≤ m) :
    ((Set.principalSegIio k).cocone (prefixDiagram d m)).ι.app i ≫
      prefixAfterDesc d hmk s = s.ι.app i := by
  let a : Set.Iio k := ⟨m, hmk⟩
  have hn : prefixMap d m (homOfLE hi : i ⟶ a) ≫ s.ι.app a = s.ι.app i := by
    have hn := s.ι.naturality (homOfLE hi : i ⟶ a)
    simp only [Functor.const_obj_obj] at hn
    have he : prefixMap d m ((Set.principalSegIio k).monotone.functor.map
          (homOfLE (show i ≤ a from hi))) =
        prefixMap d m (homOfLE hi : i.val ⟶ a.val) := by
      apply congrArg (fun q : i.val ⟶ a.val ↦ prefixMap d m q)
      subsingleton
    convert hn using 1
    · rfl
    · exact congrArg (fun q ↦ q ≫ s.ι.app a) he.symm
    · simp
  change prefixMap d m (homOfLE i.property.le) ≫
    ((prefixObjIsoOfGe d hmk.le).hom ≫ (prefixObjIsoOfLe d (le_refl m)).inv ≫ s.ι.app a) = _
  rw [prefixMap_eq_of_le_of_ge d m (homOfLE i.property.le) hi hmk.le]
  rw [prefixMap_eq_of_le d m (homOfLE hi : i ⟶ a) hi (le_refl m)] at hn
  simp only [Functor.const_obj_obj, Category.assoc, cancelIso] at hn ⊢
  exact hn

lemma prefixAfterDesc_fac_of_not_le (d : SubcellDiagram h) {k m : J} (hmk : m < k)
    (s : Cocone ((Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m))
    (i : Set.Iio k) (hi : ¬i.val ≤ m) :
    ((Set.principalSegIio k).cocone (prefixDiagram d m)).ι.app i ≫
      prefixAfterDesc d hmk s = s.ι.app i := by
  let a : Set.Iio k := ⟨m, hmk⟩
  have hmi : m ≤ i.val := le_of_not_ge hi
  have hn : prefixMap d m (homOfLE hmi : a ⟶ i) ≫ s.ι.app i = s.ι.app a := by
    have hn := s.ι.naturality (homOfLE hmi : a ⟶ i)
    simp only [Functor.const_obj_obj] at hn
    have he : prefixMap d m ((Set.principalSegIio k).monotone.functor.map
          (homOfLE (show a ≤ i from hmi))) =
        prefixMap d m (homOfLE hmi : a.val ⟶ i.val) := by
      apply congrArg (fun q : a.val ⟶ i.val ↦ prefixMap d m q)
      subsingleton
    convert hn using 1
    · rfl
    · exact congrArg (fun q ↦ q ≫ s.ι.app i) he.symm
    · simp
  change prefixMap d m (homOfLE i.property.le) ≫
    ((prefixObjIsoOfGe d hmk.le).hom ≫ (prefixObjIsoOfLe d (le_refl m)).inv ≫ s.ι.app a) = _
  rw [prefixMap_eq_of_ge d m (homOfLE i.property.le) hmi hmk.le]
  rw [prefixMap_eq_of_ge d m (homOfLE hmi : a ⟶ i) (le_refl m) hmi] at hn
  rw [← hn]
  simp [prefixObjIsoOfGe_self, Category.assoc]

lemma prefixAfterDesc_fac (d : SubcellDiagram h) {k m : J} (hmk : m < k)
    (s : Cocone ((Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m))
    (i : Set.Iio k) :
    ((Set.principalSegIio k).cocone (prefixDiagram d m)).ι.app i ≫
      prefixAfterDesc d hmk s = s.ι.app i := by
  by_cases hi : i.val ≤ m
  · exact prefixAfterDesc_fac_of_le d hmk s i hi
  · exact prefixAfterDesc_fac_of_not_le d hmk s i hi

lemma prefixAfterDesc_uniq (d : SubcellDiagram h) {k m : J} (hmk : m < k)
    (s : Cocone ((Set.principalSegIio k).monotone.functor ⋙ prefixDiagram d m))
    (q : ((Set.principalSegIio k).cocone (prefixDiagram d m)).pt ⟶ s.pt)
    (hq : ∀ i, ((Set.principalSegIio k).cocone (prefixDiagram d m)).ι.app i ≫ q =
      s.ι.app i) : q = prefixAfterDesc d hmk s := by
  let a : Set.Iio k := ⟨m, hmk⟩
  let ek := prefixObjIsoOfGe d hmk.le
  let em := prefixObjIsoOfLe d (le_refl m)
  let e : prefixObj d m m ≅ prefixObj d m k := em ≪≫ ek.symm
  have he : e.hom = prefixMap d m (homOfLE hmk.le) := by
    change em.hom ≫ ek.inv = _
    exact (prefixMap_eq_of_ge d m (homOfLE hmk.le) (le_refl m) hmk.le).symm
  have hq' := hq a
  change prefixMap d m (homOfLE hmk.le) ≫ q = s.ι.app a at hq'
  calc
    q = e.inv ≫ e.hom ≫ q := by simp
    _ = e.inv ≫ prefixMap d m (homOfLE hmk.le) ≫ q := by rw [he]
    _ = e.inv ≫ s.ι.app a := by rw [hq']
    _ = ek.hom ≫ em.inv ≫ s.ι.app a := by simp [e, Category.assoc]

/-- Continuity of a full-index cutoff after its cutoff stage. -/
noncomputable def prefixIsColimitAtLimitOfNotLe (d : SubcellDiagram h) {k m : J}
    (_hk : Order.IsSuccLimit k) (hkm : ¬k ≤ m) :
    IsColimit ((Set.principalSegIio k).cocone (prefixDiagram d m)) where
  desc := prefixAfterDesc d (lt_of_not_ge hkm)
  fac := prefixAfterDesc_fac d (lt_of_not_ge hkm)
  uniq := prefixAfterDesc_uniq d (lt_of_not_ge hkm)

/-- Continuity of a full-index cutoff at every limit stage. -/
noncomputable def prefixIsColimitAtLimit (d : SubcellDiagram h) {k m : J}
    (hk : Order.IsSuccLimit k) :
    IsColimit ((Set.principalSegIio k).cocone (prefixDiagram d m)) := by
  by_cases hkm : k ≤ m
  · exact prefixIsColimitAtLimitOfLe d hk hkm
  · exact prefixIsColimitAtLimitOfNotLe d hk hkm

/-- The full-index cutoff as a selected-cell subdiagram. -/
@[expose, implicit_reducible]
noncomputable def cutoffFull (d : SubcellDiagram h) (m : J) : SubcellDiagram h where
  cells := {k | k < m ∧ k ∈ d.cells}
  F := prefixDiagram d m
  toOriginal := prefixToOriginal d m
  isWellOrderContinuous := ⟨fun _ hk ↦ ⟨prefixIsColimitAtLimit d hk⟩⟩
  target := d.F.obj m
  incl := prefixIncl d m
  isColimit := prefixIsColimit d m
  cellular k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    let a := d.attachment k hk hc.2
    let ek := prefixObjIsoOfLe d hc.1.le
    let es := prefixObjIsoOfLe d hsm
    refine ⟨a.A, a.B, a.generator, a.attaching ≫ ek.inv, a.inclusion ≫ es.inv,
      a.generator_mem, ?_, ?_⟩
    · apply a.sub.of_iso (Iso.refl _) ek.symm (Iso.refl _) es.symm
      · simp
      · simp
      · change d.F.map (homOfLE (Order.le_succ k)) ≫ es.inv =
          ek.inv ≫ prefixMap d m (homOfLE (Order.le_succ k))
        rw [prefixMap_eq_of_le d m (homOfLE (Order.le_succ k)) hc.1.le hsm]
        simp [ek, es]
      · simp
    · change IsPushout ((a.attaching ≫ ek.inv) ≫ prefixToOriginalApp d m k)
        a.generator (h.F.map (homOfLE (Order.le_succ k)))
        ((a.inclusion ≫ es.inv) ≫ prefixToOriginalApp d m (Order.succ k))
      rw [prefixToOriginalApp_of_le d hc.1.le, prefixToOriginalApp_of_le d hsm]
      simpa [ek, es, Category.assoc] using a.original
  isIso_of_not_mem k hk hc := by
    change k < m ∧ k ∈ d.cells → False at hc
    by_cases hkm : k < m
    · have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hkm
      change IsIso (prefixMap d m (homOfLE (Order.le_succ k)))
      rw [prefixMap_eq_of_le d m (homOfLE (Order.le_succ k)) hkm.le hsm]
      let _ := d.isIso_of_not_mem k hk (fun hmem ↦ hc ⟨hkm, hmem⟩)
      infer_instance
    · have hmk : m ≤ k := le_of_not_gt hkm
      have hms : m ≤ Order.succ k := hmk.trans (Order.le_succ k)
      change IsIso (prefixMap d m (homOfLE (Order.le_succ k)))
      rw [prefixMap_eq_of_ge d m (homOfLE (Order.le_succ k)) hmk hms]
      infer_instance

@[simp] lemma cutoffFull_toOriginalApp (d : SubcellDiagram h) (m k : J) :
    (cutoffFull d m).toOriginal.app k = prefixToOriginalApp d m k := rfl

lemma cutoffFull_obj_bot (d : SubcellDiagram h) (m : J) :
    (cutoffFull d m).F.obj ⊥ = d.F.obj ⊥ := by
  change d.F.obj (min ⊥ m) = d.F.obj ⊥
  rw [min_eq_left bot_le]

/-- A full cutoff of a bounded selected-cell diagram is bounded. -/
lemma bounded_cutoffFull (κ : Cardinal.{wJ}) [Fact κ.IsRegular]
    (d : SubcellDiagram h) (hd : Bounded κ d) (m : J) : Bounded κ (cutoffFull d m) where
  cells := hd.cells.of_injective
    (fun k : (cutoffFull d m).cells ↦ (⟨k.val, k.property.2⟩ : d.cells)) (by
      rintro ⟨k, hk⟩ ⟨l, hl⟩ e
      exact Subtype.ext (congrArg (fun x : d.cells ↦ x.val) e))
  bottom := by
    rw [cutoffFull_obj_bot]
    exact hd.bottom

namespace StrictObjectG

variable {d : SubcellDiagram h} (sd : StrictDataG G d)

/-- Strict attachment data on a full-index cutoff, with no generator reindexing. -/
noncomputable def cutoffFullData (m : J) : StrictDataG G (cutoffFull d m) where
  bottom := by
    let _ := sd.bottom
    change IsIso (prefixToOriginalApp d m ⊥)
    rw [prefixToOriginalApp_of_le d (bot_le : (⊥ : J) ≤ m)]
    infer_instance
  attaching k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    exact sd.attaching k hk hc.2 ≫ (prefixObjIsoOfLe d hc.1.le).inv
  inclusion k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    exact sd.inclusion k hk hc.2 ≫ (prefixObjIsoOfLe d hsm).inv
  sub k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    let ek := prefixObjIsoOfLe d hc.1.le
    let es := prefixObjIsoOfLe d hsm
    apply (sd.sub k hk hc.2).of_iso (Iso.refl _) ek.symm (Iso.refl _) es.symm
    · simp [ek]
    · simp
    · change d.F.map (homOfLE (Order.le_succ k)) ≫ es.inv =
        ek.inv ≫ prefixMap d m (homOfLE (Order.le_succ k))
      rw [prefixMap_eq_of_le d m (homOfLE (Order.le_succ k)) hc.1.le hsm]
      simp [ek, es]
    · simp [es]
  overAttaching k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    change (sd.attaching k hk hc.2 ≫ (prefixObjIsoOfLe d hc.1.le).inv) ≫
      prefixToOriginalApp d m k = _
    rw [prefixToOriginalApp_of_le d hc.1.le]
    simpa [Category.assoc] using sd.overAttaching k hk hc.2
  overInclusion k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    change (sd.inclusion k hk hc.2 ≫ (prefixObjIsoOfLe d hsm).inv) ≫
      prefixToOriginalApp d m (Order.succ k) = _
    rw [prefixToOriginalApp_of_le d hsm]
    simpa [Category.assoc] using sd.overInclusion k hk hc.2

/-- A full-index cutoff as a generic strict selected-cell object. -/
@[expose, implicit_reducible]
noncomputable def cutoffFull (m : J) : StrictObjectG h G where
  toSubcell := SubcellDiagram.cutoffFull d m
  data := cutoffFullData sd m

end StrictObjectG

/-- The stage natural transformation from a full-index cutoff to its original subdiagram. -/
@[expose, implicit_reducible]
noncomputable def cutoffFullStages (d : SubcellDiagram h) (m : J) : prefixDiagram d m ⟶ d.F where
  app k := d.F.map (homOfLE (min_le_left k m))
  naturality k l φ := by
    change d.F.map _ ≫ d.F.map _ = d.F.map _ ≫ d.F.map φ
    rw [← d.F.map_comp, ← d.F.map_comp]
    apply congrArg d.F.map
    subsingleton

lemma cutoffFullStages_app_of_le (d : SubcellDiagram h) {m k : J} (hk : k ≤ m) :
    (cutoffFullStages d m).app k = (prefixObjIsoOfLe d hk).hom := by
  dsimp [cutoffFullStages, prefixObjIsoOfLe, prefixObj]
  rw [← eqToHom_map d.F (min_eq_left hk)]
  apply congrArg d.F.map
  subsingleton

/-- The ordinary inclusion of a full-index cutoff into the original subdiagram. -/
@[expose, implicit_reducible]
noncomputable def cutoffFullTo (d : SubcellDiagram h) (m : J) : Hom (cutoffFull d m) d where
  stages := cutoffFullStages d m
  target := d.incl.app m
  cells := by
    intro k hmem
    change k < m ∧ k ∈ d.cells at hmem
    exact hmem.2
  overOriginal := by
    ext k
    change d.F.map _ ≫ d.toOriginal.app k = d.toOriginal.app _ ≫ h.F.map _
    rw [d.toOriginal.naturality]
  incl := by
    ext k
    change d.F.map _ ≫ d.incl.app k = d.F.map _ ≫ d.incl.app m
    rw [d.incl.naturality, d.incl.naturality]
    simp
  cellular k _hk hc a := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    let ek := prefixObjIsoOfLe d hc.1.le
    let es := prefixObjIsoOfLe d hsm
    apply a.sub.of_iso (Iso.refl _) ek (Iso.refl _) es
    · rw [cutoffFullStages_app_of_le d hc.1.le]
      simp [ek]
    · simp
    · change prefixMap d m (homOfLE (Order.le_succ k)) ≫ es.hom =
        ek.hom ≫ d.F.map (homOfLE (Order.le_succ k))
      rw [prefixMap_eq_of_le d m (homOfLE (Order.le_succ k)) hc.1.le hsm]
      simp [ek, es]
    · rw [cutoffFullStages_app_of_le d hsm]
      simp [es]

/-- The strict inclusion of a full-index cutoff into the original strict object. -/
@[expose, implicit_reducible]
noncomputable def cutoffFullToStrict {d : SubcellDiagram h} (sd : StrictDataG G d) (m : J) :
    StrictHomG (StrictObjectG.cutoffFull sd m) ⟨d, sd⟩ where
  toHom := cutoffFullTo d m
  attaching k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    change (sd.attaching k hk hc.2 ≫ (prefixObjIsoOfLe d hc.1.le).inv) ≫
      (cutoffFullStages d m).app k = sd.attaching k hk hc.2
    rw [cutoffFullStages_app_of_le d hc.1.le]
    simp [Category.assoc]
  inclusion k hk hc := by
    change k < m ∧ k ∈ d.cells at hc
    have hsm : Order.succ k ≤ m := Order.succ_le_of_lt hc.1
    change (sd.inclusion k hk hc.2 ≫ (prefixObjIsoOfLe d hsm).inv) ≫
      (cutoffFullStages d m).app (Order.succ k) = sd.inclusion k hk hc.2
    rw [cutoffFullStages_app_of_le d hsm]
    simp [Category.assoc]

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
