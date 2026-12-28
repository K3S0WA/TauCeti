/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.LeftLiftedAccessible
public import TauCeti.CategoryTheory.MorphismProperty.RightLiftedAccessible
public import Mathlib.CategoryTheory.Whiskering

/-!
# Lifted factorizations from projection adjunctions

For a left-adjoint projection from lifted cloven left maps, every counit source component is
invertible. Transporting along the resulting source isomorphism gives a functorial factorization
whose first factor is lifted cloven left and whose counit square has identity source component.
Dually, a right-adjoint projection from lifted cloven right maps has invertible unit target
components, and transport gives a factorization whose second factor is lifted cloven right.

The constructions take an arbitrary adjunction explicitly. The final two declarations instantiate
the chosen adjunctions under the hypotheses of §4.1.2 and §4.1.3.

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, Proposition 2.15
  and its dual.
-/

public section

namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The canonical left-cloven lift of an identity arrow. -/
private noncomputable abbrev clovLLeftLiftedIdentity (X : K) :
    StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) := by
  letI : IsIso (V.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))).hom := by
    -- `mapArrow` sends an identity arrow to an identity arrow.
    dsimp [Functor.mapArrow]
    infer_instance
  exact ⟨CategoryTheory.Arrow.mk (𝟙 X), FunctorialFactorizationData.ClovL.ofIsIso
    h.functorialFactorizationData (V.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))), rfl⟩

/-- Lift any square out of an identity to a map of lifted left-cloven objects. -/
private noncomputable def clovLLeftLiftedIdentityHom {X : K}
    {A : StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (sq : CategoryTheory.Arrow.mk (𝟙 X) ⟶ A.fst) : clovLLeftLiftedIdentity V h X ⟶ A := by
  letI : IsIso (V.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))).hom := by
    -- `mapArrow` sends an identity arrow to an identity arrow.
    dsimp [Functor.mapArrow]
    infer_instance
  let B := clovLLeftLiftedIdentity V h X
  let φ : B.snd.obj ⟶ A.snd.obj := eqToHom B.eq.symm ≫ V.mapArrow.map sq ≫ eqToHom A.eq
  refine ⟨sq, FunctorialFactorizationData.ClovL.homMk φ ?_, ?_⟩
  · simpa [B, clovLLeftLiftedIdentity] using
      FunctorialFactorizationData.ClovL.ofIsIso_compatibility
        (A := V.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X)))
        h.functorialFactorizationData A.snd φ
  · rw [FunctorialFactorizationData.ClovL.forget_homMk]
    -- Strict compatibility is cancellation of the two endpoint identifications.
    dsimp only [φ]
    have cancel (k : V.mapArrow.obj B.fst ⟶
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData).obj A.snd) :
        eqToHom B.eq ≫ eqToHom B.eq.symm ≫ k = k := by
      rw [eqToHom_trans_assoc]
      exact Category.id_comp k
    exact (cancel (V.mapArrow.map sq ≫ eqToHom A.eq)).symm

/-- The source component of the projection counit is an isomorphism. -/
noncomputable def clovLLeftLiftedCounitSourceIso
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : ((StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
        (G.obj f)).left ≅ f.left := by
  let P := StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)
  let A := clovLLeftLiftedIdentity V h f.left
  let B := clovLLeftLiftedIdentity V h (P.obj (G.obj f)).left
  let topSq : CategoryTheory.Arrow.mk (𝟙 (P.obj (G.obj f)).left) ⟶
      CategoryTheory.Arrow.mk (𝟙 f.left) :=
    CategoryTheory.Arrow.homMk (adj.counit.app f).left (adj.counit.app f).left (by simp)
  let top : B ⟶ A := clovLLeftLiftedIdentityHom V h topSq
  let leftSq : CategoryTheory.Arrow.mk (𝟙 (P.obj (G.obj f)).left) ⟶ P.obj (G.obj f) :=
    CategoryTheory.Arrow.homMk (𝟙 _) (P.obj (G.obj f)).hom (by simp)
  let left : B ⟶ G.obj f := clovLLeftLiftedIdentityHom V h leftSq
  let q : A.fst ⟶ f := CategoryTheory.Arrow.homMk (𝟙 _) f.hom (by
    simp [A, clovLLeftLiftedIdentity])
  let d : A ⟶ G.obj f := adj.homEquiv A f q
  have hd : P.map d ≫ adj.counit.app f = q := by
    simpa only [d, Adjunction.homEquiv_counit] using (adj.homEquiv A f).symm_apply_apply q
  have hcomm : top ≫ d = left := by
    apply (adj.homEquiv B f).symm.injective
    simp only [Adjunction.homEquiv_counit]
    rw [Functor.map_comp, Category.assoc, hd]
    apply CategoryTheory.Arrow.hom_ext
    · change (adj.counit.app f).left ≫ 𝟙 f.left = 𝟙 _ ≫ (adj.counit.app f).left
      simp
    · dsimp
      exact (adj.counit.app f).w
  refine Iso.mk (adj.counit.app f).left (P.map d).left ?_ ?_
  · exact congrArg CategoryTheory.Arrow.Hom.left
      (congrArg StrictCategoricalPullback.Hom.fst hcomm)
  · exact congrArg CategoryTheory.Arrow.Hom.left hd

end CategoryTheory.MorphismProperty


namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The canonical right-cloven lift of an identity arrow. -/
private noncomputable abbrev clovRRightLiftedIdentity (X : C) :
    StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) := by
  letI : IsIso (U.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))).hom := by
    -- `mapArrow` sends an identity arrow to an identity arrow.
    dsimp [Functor.mapArrow]
    infer_instance
  exact ⟨CategoryTheory.Arrow.mk (𝟙 X), FunctorialFactorizationData.ClovR.ofIsIso
    h.functorialFactorizationData (U.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))), rfl⟩

/-- Lift any square into an identity to a map of lifted right-cloven objects. -/
private noncomputable def clovRRightLiftedIdentityHom {X : C}
    {A : StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (sq : A.fst ⟶ CategoryTheory.Arrow.mk (𝟙 X)) : A ⟶ clovRRightLiftedIdentity U h X := by
  letI : IsIso (U.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X))).hom := by
    -- `mapArrow` sends an identity arrow to an identity arrow.
    dsimp [Functor.mapArrow]
    infer_instance
  let B := clovRRightLiftedIdentity U h X
  let φ : A.snd.obj ⟶ B.snd.obj := eqToHom A.eq.symm ≫ U.mapArrow.map sq ≫ eqToHom B.eq
  refine ⟨sq, FunctorialFactorizationData.ClovR.homMk φ ?_, ?_⟩
  · simpa [B, clovRRightLiftedIdentity] using
      FunctorialFactorizationData.ClovR.ofIsIso_compatibility
        (B := U.mapArrow.obj (CategoryTheory.Arrow.mk (𝟙 X)))
        h.functorialFactorizationData A.snd φ
  · rw [FunctorialFactorizationData.ClovR.forget_homMk]
    -- Strict compatibility is cancellation of the two endpoint identifications.
    dsimp only [φ]
    have cancel (k : U.mapArrow.obj A.fst ⟶
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData).obj B.snd) :
        eqToHom A.eq ≫ eqToHom A.eq.symm ≫ k = k := by
      rw [eqToHom_trans_assoc]
      exact Category.id_comp k
    exact (cancel (U.mapArrow.map sq ≫ eqToHom B.eq)).symm

/-- The target component of the projection unit is an isomorphism. -/
noncomputable def clovRRightLiftedUnitTargetIso
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : f.right ≅ ((StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
        (F.obj f)).right := by
  let P := StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)
  let A := clovRRightLiftedIdentity U h f.right
  let B := clovRRightLiftedIdentity U h (P.obj (F.obj f)).right
  let topSq : CategoryTheory.Arrow.mk (𝟙 f.right) ⟶
      CategoryTheory.Arrow.mk (𝟙 (P.obj (F.obj f)).right) :=
    CategoryTheory.Arrow.homMk (adj.unit.app f).right (adj.unit.app f).right (by simp)
  let top : A ⟶ B := clovRRightLiftedIdentityHom U h topSq
  let rightSq : P.obj (F.obj f) ⟶ CategoryTheory.Arrow.mk (𝟙 (P.obj (F.obj f)).right) :=
    CategoryTheory.Arrow.homMk (P.obj (F.obj f)).hom (𝟙 _) (by simp)
  let right : F.obj f ⟶ B := clovRRightLiftedIdentityHom U h rightSq
  let q : f ⟶ A.fst := CategoryTheory.Arrow.homMk f.hom (𝟙 _) (by
    simp [A, clovRRightLiftedIdentity])
  let d : F.obj f ⟶ A := (adj.homEquiv f A).symm q
  have hd : adj.unit.app f ≫ P.map d = q := by
    simpa only [d, Adjunction.homEquiv_apply] using (adj.homEquiv f A).apply_symm_apply q
  have hsq : q ≫ P.map top = adj.unit.app f ≫ P.map right := by
    apply CategoryTheory.Arrow.hom_ext
    · exact (adj.unit.app f).w.symm
    -- The target component consists of the two identity compositions.
    · change 𝟙 f.right ≫ (adj.unit.app f).right = (adj.unit.app f).right ≫ 𝟙 _
      simp
  have hcomm : d ≫ top = right := by
    apply (adj.homEquiv f B).injective
    simp only [Adjunction.homEquiv_apply]
    calc
      _ = (adj.unit.app f ≫ P.map d) ≫ P.map top := by rw [P.map_comp, Category.assoc]
      _ = q ≫ P.map top := by rw [hd]; rfl
      _ = adj.unit.app f ≫ P.map right := hsq
  refine Iso.mk (adj.unit.app f).right (P.map d).right ?_ ?_
  · exact congrArg CategoryTheory.Arrow.Hom.right hd
  · exact congrArg CategoryTheory.Arrow.Hom.right (congrArg StrictCategoricalPullback.Hom.fst hcomm)

/-- The forward map of the unit target isomorphism is the unit target component. -/
@[simp] lemma clovRRightLiftedUnitTargetIso_hom
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedUnitTargetIso U h adj f).hom = (adj.unit.app f).right := by
  simp only [clovRRightLiftedUnitTargetIso]

/-- The unit target isomorphisms are natural in the base arrow. -/
noncomputable def clovRRightLiftedUnitTargetNatIso
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :
    Arrow.rightFunc ≅ (F ⋙ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) ⋙
        Arrow.rightFunc) :=
  NatIso.ofComponents (clovRRightLiftedUnitTargetIso U h adj) (fun φ => by
    simpa only [clovRRightLiftedUnitTargetIso_hom, Functor.comp_map, Functor.id_map,
      Functor.comp_obj, Functor.id_obj, CategoryTheory.Arrow.rightFunc_map,
      CategoryTheory.Arrow.comp_right] using
        congrArg CategoryTheory.Arrow.Hom.right (adj.unit.naturality φ))

/-- The forward natural unit-target transformation has the expected components. -/
@[simp] lemma clovRRightLiftedUnitTargetNatIso_hom_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedUnitTargetNatIso U h adj).hom.app f =
      (clovRRightLiftedUnitTargetIso U h adj f).hom := by
  simp only [clovRRightLiftedUnitTargetNatIso, NatIso.ofComponents_hom_app]

/-- The inverse natural unit-target transformation has the expected components. -/
@[simp] lemma clovRRightLiftedUnitTargetNatIso_inv_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedUnitTargetNatIso U h adj).inv.app f =
      (clovRRightLiftedUnitTargetIso U h adj f).inv := by
  simp only [clovRRightLiftedUnitTargetNatIso, NatIso.ofComponents_inv_app]

/-- The first factor induced by the projection unit. -/
noncomputable def clovRRightLiftedI
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :
    Arrow.leftFunc ⟶ (F ⋙ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) ⋙
        Arrow.leftFunc) :=
  Functor.whiskerRight adj.unit Arrow.leftFunc

/-- The second factor induced by the projection unit. -/
noncomputable def clovRRightLiftedP
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :
    (F ⋙ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) ⋙
        Arrow.leftFunc) ⟶ Arrow.rightFunc :=
  Functor.whiskerLeft (F ⋙ StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
      Arrow.leftToRight ≫ (clovRRightLiftedUnitTargetNatIso U h adj).inv

/-- The first factor is the unit source component. -/
@[simp] lemma clovRRightLiftedI_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedI U h adj).app f = (adj.unit.app f).left := by
  simp only [clovRRightLiftedI, Functor.whiskerRight_app, CategoryTheory.Arrow.leftFunc_map]

/-- The second factor is the lifted arrow followed by the unit-target inverse. -/
@[simp] lemma clovRRightLiftedP_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedP U h adj).app f =
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
          (F.obj f)).hom ≫ (clovRRightLiftedUnitTargetIso U h adj f).inv := by
  simp only [clovRRightLiftedP, NatTrans.comp_app, Functor.whiskerLeft_app,
    clovRRightLiftedUnitTargetNatIso_inv_app, Arrow.leftToRight_app,
    Functor.comp_obj]

/-- The unit-induced maps factor the given arrow. -/
lemma clovR_rightLifted_fac_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedI U h adj).app f ≫
      (clovRRightLiftedP U h adj).app f = f.hom := by
  have hw : (adj.unit.app f).left ≫
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
          (F.obj f)).hom = f.hom ≫ (adj.unit.app f).right := by
    simpa only [Functor.comp_obj, Functor.id_obj] using (adj.unit.app f).w
  rw [clovRRightLiftedI_app, clovRRightLiftedP_app, ← Category.assoc, hw,
    ← clovRRightLiftedUnitTargetIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.MorphismProperty


namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The forward map of the counit source isomorphism is the counit source component. -/
@[simp] lemma clovLLeftLiftedCounitSourceIso_hom
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedCounitSourceIso V h adj f).hom = (adj.counit.app f).left := by
  simp only [clovLLeftLiftedCounitSourceIso]

/-- The counit source isomorphisms are natural in the base arrow. -/
noncomputable def clovLLeftLiftedCounitSourceNatIso
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G) :
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⋙
        Arrow.leftFunc) ≅ Arrow.leftFunc :=
  NatIso.ofComponents (clovLLeftLiftedCounitSourceIso V h adj) (fun φ => by
    simpa only [clovLLeftLiftedCounitSourceIso_hom, Functor.comp_map, Functor.id_map,
      Functor.comp_obj, Functor.id_obj, CategoryTheory.Arrow.leftFunc_map,
      CategoryTheory.Arrow.comp_left] using
        congrArg CategoryTheory.Arrow.Hom.left (adj.counit.naturality φ))

/-- The forward natural counit-source transformation has the expected components. -/
@[simp] lemma clovLLeftLiftedCounitSourceNatIso_hom_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedCounitSourceNatIso V h adj).hom.app f =
      (clovLLeftLiftedCounitSourceIso V h adj f).hom := by
  simp only [clovLLeftLiftedCounitSourceNatIso, NatIso.ofComponents_hom_app]

/-- The inverse natural counit-source transformation has the expected components. -/
@[simp] lemma clovLLeftLiftedCounitSourceNatIso_inv_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedCounitSourceNatIso V h adj).inv.app f =
      (clovLLeftLiftedCounitSourceIso V h adj f).inv := by
  simp only [clovLLeftLiftedCounitSourceNatIso, NatIso.ofComponents_inv_app]

/-- The first factor induced by the projection counit. -/
noncomputable def clovLLeftLiftedI
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G) :
    Arrow.leftFunc ⟶ (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⋙
        Arrow.rightFunc) :=
  (clovLLeftLiftedCounitSourceNatIso V h adj).inv ≫
    Functor.whiskerLeft (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData))
        Arrow.leftToRight

/-- The second factor induced by the projection counit. -/
noncomputable def clovLLeftLiftedP
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G) :
    (G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⋙
        Arrow.rightFunc) ⟶ Arrow.rightFunc :=
  Functor.whiskerRight adj.counit Arrow.rightFunc

/-- The first factor is the counit-source inverse followed by the lifted arrow. -/
@[simp] lemma clovLLeftLiftedI_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedI V h adj).app f =
      (clovLLeftLiftedCounitSourceIso V h adj f).inv ≫
        ((StrictCategoricalPullback.π₁ V.mapArrow
          (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
            (G.obj f)).hom := by
  simp only [clovLLeftLiftedI, NatTrans.comp_app, Functor.whiskerLeft_app,
    clovLLeftLiftedCounitSourceNatIso_inv_app, Arrow.leftToRight_app,
    Functor.comp_obj]

/-- The second factor is the counit target component. -/
@[simp] lemma clovLLeftLiftedP_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedP V h adj).app f = (adj.counit.app f).right := by
  simp only [clovLLeftLiftedP, Functor.whiskerRight_app, CategoryTheory.Arrow.rightFunc_map]

/-- The counit-induced maps factor the given arrow. -/
lemma clovL_leftLifted_fac_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedI V h adj).app f ≫
      (clovLLeftLiftedP V h adj).app f = f.hom := by
  have hw : (adj.counit.app f).left ≫ f.hom =
      ((StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
          (G.obj f)).hom ≫ (adj.counit.app f).right := by
    simpa only [Functor.comp_obj, Functor.id_obj] using (adj.counit.app f).w
  rw [clovLLeftLiftedI_app, clovLLeftLiftedP_app, Category.assoc, ← hw,
    ← clovLLeftLiftedCounitSourceIso_hom]
  exact (clovLLeftLiftedCounitSourceIso V h adj f).inv_hom_id_assoc f.hom

end CategoryTheory.MorphismProperty


namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The counit source isomorphism gives an iso to the first-factor arrow. -/
noncomputable def clovLLeftLiftedArrowIso
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
        (G.obj f) ≅ CategoryTheory.Arrow.mk ((clovLLeftLiftedI V h adj).app f) where
  hom := CategoryTheory.Arrow.homMk (clovLLeftLiftedCounitSourceIso V h adj f).hom (𝟙 _) (by
    simp only [clovLLeftLiftedI_app, CategoryTheory.Arrow.mk_hom, Category.comp_id,
      Iso.hom_inv_id_assoc])
  inv := CategoryTheory.Arrow.homMk (clovLLeftLiftedCounitSourceIso V h adj f).inv (𝟙 _) (by
    rw [clovLLeftLiftedI_app]
    simp)
  hom_inv_id := by
    apply CategoryTheory.Arrow.hom_ext
    · exact (clovLLeftLiftedCounitSourceIso V h adj f).hom_inv_id
    · simp
  inv_hom_id := by
    apply CategoryTheory.Arrow.hom_ext
    · exact (clovLLeftLiftedCounitSourceIso V h adj f).inv_hom_id
    · simp

/-- The left component of the forward arrow isomorphism is the counit source map. -/
@[simp] lemma clovLLeftLiftedArrowIso_hom_left
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedArrowIso V h adj f).hom.left =
      (clovLLeftLiftedCounitSourceIso V h adj f).hom := by
  simp only [clovLLeftLiftedArrowIso, CategoryTheory.Arrow.homMk_left]

/-- The right component of the forward arrow isomorphism is the identity. -/
@[simp] lemma clovLLeftLiftedArrowIso_hom_right
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedArrowIso V h adj f).hom.right = 𝟙 _ := by
  simp only [clovLLeftLiftedArrowIso, CategoryTheory.Arrow.homMk_right]

/-- The left component of the inverse arrow isomorphism is the counit source inverse. -/
@[simp] lemma clovLLeftLiftedArrowIso_inv_left
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedArrowIso V h adj f).inv.left =
      (clovLLeftLiftedCounitSourceIso V h adj f).inv := by
  simp only [clovLLeftLiftedArrowIso, CategoryTheory.Arrow.homMk_left]

/-- The right component of the inverse arrow isomorphism is the identity. -/
@[simp] lemma clovLLeftLiftedArrowIso_inv_right
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedArrowIso V h adj f).inv.right = 𝟙 _ := by
  simp only [clovLLeftLiftedArrowIso, CategoryTheory.Arrow.homMk_right]

/-- The strict cloven lift obtained by transporting along `clovLLeftLiftedArrowIso`. -/
noncomputable def clovLLeftLiftedTransport
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) := by
  letI := isIsofibration_clovL_leftLifted_π₁ V h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovLLeftLiftedArrowIso V h adj f)).choose

/-- The isomorphism from the original right-adjoint value to its strict transport. -/
noncomputable def clovLLeftLiftedTransportIso
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : G.obj f ≅ clovLLeftLiftedTransport V h adj f := by
  letI := isIsofibration_clovL_leftLifted_π₁ V h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovLLeftLiftedArrowIso V h adj f)).choose_spec.choose

/-- The transport isomorphism lifts the arrow isomorphism through the projection. -/
lemma clovLLeftLiftedTransport_isHomLift
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).IsHomLift
        (clovLLeftLiftedArrowIso V h adj f).hom
          (clovLLeftLiftedTransportIso V h adj f).hom := by
  let _ := isIsofibration_clovL_leftLifted_π₁ V h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovLLeftLiftedArrowIso V h adj f)).choose_spec.choose_spec

/-- The strict projection of the transported object is the first-factor arrow. -/
lemma clovLLeftLiftedTransport_obj_eq
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
        (clovLLeftLiftedTransport V h adj f) =
      CategoryTheory.Arrow.mk ((clovLLeftLiftedI V h adj).app f) := by
  let _ := clovLLeftLiftedTransport_isHomLift V h adj f
  exact IsHomLift.codomain_eq (StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData))
      (clovLLeftLiftedArrowIso V h adj f).hom (clovLLeftLiftedTransportIso V h adj f).hom

/-- The counit square in normalized form `(𝟙, ρ_f)`. -/
noncomputable def clovLLeftLiftedCounitHom
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : CategoryTheory.Arrow.mk ((clovLLeftLiftedI V h adj).app f) ⟶ f :=
  CategoryTheory.Arrow.homMk (𝟙 _) ((clovLLeftLiftedP V h adj).app f)
    ((Category.id_comp _).trans (clovL_leftLifted_fac_app V h adj f).symm)

/-- The normalized counit square has identity source component. -/
@[simp] lemma clovLLeftLiftedCounitHom_left
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedCounitHom V h adj f).left = 𝟙 f.left := by
  simp only [clovLLeftLiftedCounitHom, CategoryTheory.Arrow.homMk_left,
    CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.leftFunc_obj]

/-- The normalized counit square has the second factor as target component. -/
@[simp] lemma clovLLeftLiftedCounitHom_right
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedCounitHom V h adj f).right =
      (clovLLeftLiftedP V h adj).app f := by
  simp only [clovLLeftLiftedCounitHom, CategoryTheory.Arrow.homMk_right]

/-- The actual counit transported along the strict lift is `clovLLeftLiftedCounitHom`. -/
lemma clovLLeftLiftedTransport_counit
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) :
    eqToHom (clovLLeftLiftedTransport_obj_eq V h adj f).symm ≫
      (StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).map
          (clovLLeftLiftedTransportIso V h adj f).inv ≫ adj.counit.app f =
        clovLLeftLiftedCounitHom V h adj f := by
  let P := StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)
  let _ := clovLLeftLiftedTransport_isHomLift V h adj f
  have hmap := IsHomLift.fac' P (clovLLeftLiftedArrowIso V h adj f).inv
    (clovLLeftLiftedTransportIso V h adj f).inv
  have hdom : IsHomLift.domain_eq P (clovLLeftLiftedArrowIso V h adj f).inv
      (clovLLeftLiftedTransportIso V h adj f).inv = clovLLeftLiftedTransport_obj_eq V h adj f :=
    Subsingleton.elim _ _
  have hcod : IsHomLift.codomain_eq P (clovLLeftLiftedArrowIso V h adj f).inv
      (clovLLeftLiftedTransportIso V h adj f).inv = rfl := Subsingleton.elim _ _
  rw [hdom, hcod] at hmap
  rw [hmap]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  apply CategoryTheory.Arrow.hom_ext
  · simp only [Category.comp_id, clovLLeftLiftedArrowIso, CategoryTheory.Arrow.homMk_left,
      CategoryTheory.Arrow.comp_left, clovLLeftLiftedCounitHom_left,
      ← clovLLeftLiftedCounitSourceIso_hom, Iso.inv_hom_id, CategoryTheory.Arrow.mk_left,
      CategoryTheory.Arrow.leftFunc_obj]
  · simp [clovLLeftLiftedArrowIso, clovLLeftLiftedCounitHom]

/-- The first factor belongs to the inverse image of the left class. -/
lemma clovLLeftLiftedI_mem
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (L.inverseImage V) ((clovLLeftLiftedI V h adj).app f) := by
  let P := StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)
  have hm : ObjectProperty.ofObj P.obj
      (CategoryTheory.Arrow.mk ((clovLLeftLiftedI V h adj).app f)) :=
    (ObjectProperty.ofObj_iff _ _).mpr ⟨clovLLeftLiftedTransport V h adj f,
      clovLLeftLiftedTransport_obj_eq V h adj f⟩
  rw [image_clovL_leftLifted_π₁ V h] at hm
  exact hm

/-- The functorial factorization with lifted-cloven first factor induced by the counit. -/
-- Exposed because the `Z_map`, `i_app` and `p_app` statements depend on its object action.
@[expose]
noncomputable def clovLLeftLiftedFactorization
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G) :
    FunctorialFactorizationData (L.inverseImage V) ⊤ where
  Z := G ⋙ StrictCategoricalPullback.π₁ V.mapArrow
    (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⋙ Arrow.rightFunc
  i := clovLLeftLiftedI V h adj
  p := clovLLeftLiftedP V h adj
  fac := by ext f; exact clovL_leftLifted_fac_app V h adj f
  hi := clovLLeftLiftedI_mem V h adj
  hp _ := trivial

/-- The middle object of the counit-induced factorization is the lifted arrow's target. -/
@[simp] lemma clovLLeftLiftedFactorization_Z_obj
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedFactorization V h adj).Z.obj f =
      ((StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).obj
          (G.obj f)).right := by
  simp only [clovLLeftLiftedFactorization, Functor.comp_obj,
    CategoryTheory.Arrow.rightFunc_obj]

/-- The middle-object action on squares is the lifted right component. -/
@[simp] lemma clovLLeftLiftedFactorization_Z_map
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    {f g : Arrow K} (φ : f ⟶ g) : (clovLLeftLiftedFactorization V h adj).Z.map φ =
      ((StrictCategoricalPullback.π₁ V.mapArrow
        (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)).map
          (G.map φ)).right := by
  simp only [clovLLeftLiftedFactorization,
    Functor.comp_map, CategoryTheory.Arrow.rightFunc_map]

/-- The first factor of the packaged counit-induced factorization is `clovLLeftLiftedI`. -/
@[simp] lemma clovLLeftLiftedFactorization_i_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedFactorization V h adj).i.app f =
      (clovLLeftLiftedI V h adj).app f := by
  simp only [clovLLeftLiftedFactorization]

/-- The second factor of the packaged counit-induced factorization is `clovLLeftLiftedP`. -/
@[simp] lemma clovLLeftLiftedFactorization_p_app
    {G : Arrow K ⥤ StrictCategoricalPullback V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)}
    (adj : StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData) ⊣ G)
    (f : Arrow K) : (clovLLeftLiftedFactorization V h adj).p.app f =
      (clovLLeftLiftedP V h adj).app f := by
  simp only [clovLLeftLiftedFactorization]

end CategoryTheory.MorphismProperty


namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The unit target isomorphism gives an iso to the second-factor arrow. -/
noncomputable def clovRRightLiftedArrowIso
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
        (F.obj f) ≅ CategoryTheory.Arrow.mk ((clovRRightLiftedP U h adj).app f) where
  hom := CategoryTheory.Arrow.homMk (𝟙 _) (clovRRightLiftedUnitTargetIso U h adj f).inv (by
    simp only [clovRRightLiftedP_app, CategoryTheory.Arrow.mk_hom, Category.id_comp])
  inv := CategoryTheory.Arrow.homMk (𝟙 _) (clovRRightLiftedUnitTargetIso U h adj f).hom (by
    simp only [clovRRightLiftedP_app, CategoryTheory.Arrow.mk_hom, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id])
  hom_inv_id := by
    apply CategoryTheory.Arrow.hom_ext
    · simp only [CategoryTheory.Arrow.comp_left, CategoryTheory.Arrow.homMk_left,
        CategoryTheory.Arrow.id_left, Category.comp_id]
    · exact (clovRRightLiftedUnitTargetIso U h adj f).inv_hom_id
  inv_hom_id := by
    apply CategoryTheory.Arrow.hom_ext
    · simp only [CategoryTheory.Arrow.comp_left, CategoryTheory.Arrow.homMk_left,
        CategoryTheory.Arrow.id_left, Category.comp_id]
    · exact (clovRRightLiftedUnitTargetIso U h adj f).hom_inv_id

/-- The left component of the forward unit arrow isomorphism is the identity. -/
@[simp] lemma clovRRightLiftedArrowIso_hom_left
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedArrowIso U h adj f).hom.left = 𝟙 _ := by
  simp only [clovRRightLiftedArrowIso, CategoryTheory.Arrow.homMk_left]

/-- The right component of the forward unit arrow isomorphism is the unit target inverse. -/
@[simp] lemma clovRRightLiftedArrowIso_hom_right
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedArrowIso U h adj f).hom.right =
      (clovRRightLiftedUnitTargetIso U h adj f).inv := by
  simp only [clovRRightLiftedArrowIso, CategoryTheory.Arrow.homMk_right]

/-- The left component of the inverse unit arrow isomorphism is the identity. -/
@[simp] lemma clovRRightLiftedArrowIso_inv_left
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedArrowIso U h adj f).inv.left = 𝟙 _ := by
  simp only [clovRRightLiftedArrowIso, CategoryTheory.Arrow.homMk_left]

/-- The right component of the inverse unit arrow isomorphism is the unit target map. -/
@[simp] lemma clovRRightLiftedArrowIso_inv_right
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedArrowIso U h adj f).inv.right =
      (clovRRightLiftedUnitTargetIso U h adj f).hom := by
  simp only [clovRRightLiftedArrowIso, CategoryTheory.Arrow.homMk_right]

/-- The strict cloven lift obtained by transporting along `clovRRightLiftedArrowIso`. -/
noncomputable def clovRRightLiftedTransport
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) := by
  letI := isIsofibration_clovR_rightLifted_π₁ U h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovRRightLiftedArrowIso U h adj f)).choose

/-- The isomorphism from the original left-adjoint value to its strict transport. -/
noncomputable def clovRRightLiftedTransportIso
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : F.obj f ≅ clovRRightLiftedTransport U h adj f := by
  letI := isIsofibration_clovR_rightLifted_π₁ U h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovRRightLiftedArrowIso U h adj f)).choose_spec.choose

/-- The transport isomorphism lifts the arrow isomorphism through the projection. -/
lemma clovRRightLiftedTransport_isHomLift
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).IsHomLift
        (clovRRightLiftedArrowIso U h adj f).hom
          (clovRRightLiftedTransportIso U h adj f).hom := by
  let _ := isIsofibration_clovR_rightLifted_π₁ U h
  exact (Functor.IsIsofibration.exists_iso_lift_dom _ rfl
    (clovRRightLiftedArrowIso U h adj f)).choose_spec.choose_spec

/-- The strict projection of the transported object is the second-factor arrow. -/
lemma clovRRightLiftedTransport_obj_eq
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
        (clovRRightLiftedTransport U h adj f) =
      CategoryTheory.Arrow.mk ((clovRRightLiftedP U h adj).app f) := by
  let _ := clovRRightLiftedTransport_isHomLift U h adj f
  exact IsHomLift.codomain_eq (StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
      (clovRRightLiftedArrowIso U h adj f).hom (clovRRightLiftedTransportIso U h adj f).hom

/-- The unit square in normalized form `(i_f, 𝟙)`. -/
noncomputable def clovRRightLiftedUnitHom
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : f ⟶ CategoryTheory.Arrow.mk ((clovRRightLiftedP U h adj).app f) :=
  CategoryTheory.Arrow.homMk ((clovRRightLiftedI U h adj).app f) (𝟙 _)
    ((clovR_rightLifted_fac_app U h adj f).trans (Category.comp_id _).symm)

/-- The normalized unit square has the first factor as source component. -/
@[simp] lemma clovRRightLiftedUnitHom_left
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedUnitHom U h adj f).left =
      (clovRRightLiftedI U h adj).app f := by
  simp only [clovRRightLiftedUnitHom, CategoryTheory.Arrow.homMk_left]

/-- The normalized unit square has identity target component. -/
@[simp] lemma clovRRightLiftedUnitHom_right
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedUnitHom U h adj f).right = 𝟙 f.right := by
  simp only [clovRRightLiftedUnitHom, CategoryTheory.Arrow.homMk_right]

/-- The actual unit transported along the strict lift is `clovRRightLiftedUnitHom`. -/
lemma clovRRightLiftedTransport_unit
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : adj.unit.app f ≫
      (StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).map
          (clovRRightLiftedTransportIso U h adj f).hom ≫
        eqToHom (clovRRightLiftedTransport_obj_eq U h adj f) =
      clovRRightLiftedUnitHom U h adj f := by
  let P := StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)
  let _ := clovRRightLiftedTransport_isHomLift U h adj f
  have hmap := IsHomLift.fac' P (clovRRightLiftedArrowIso U h adj f).hom
    (clovRRightLiftedTransportIso U h adj f).hom
  have hdom : IsHomLift.domain_eq P (clovRRightLiftedArrowIso U h adj f).hom
      (clovRRightLiftedTransportIso U h adj f).hom = rfl := Subsingleton.elim _ _
  have hcod : IsHomLift.codomain_eq P (clovRRightLiftedArrowIso U h adj f).hom
      (clovRRightLiftedTransportIso U h adj f).hom =
    clovRRightLiftedTransport_obj_eq U h adj f :=
    Subsingleton.elim _ _
  rw [hdom, hcod] at hmap
  rw [hmap]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
    Category.comp_id]
  apply CategoryTheory.Arrow.hom_ext
  -- The source component is composition with the identity.
  · change (adj.unit.app f).left ≫ 𝟙 _ = (adj.unit.app f).left
    simp
  · simp only [clovRRightLiftedArrowIso, CategoryTheory.Arrow.homMk_right,
      CategoryTheory.Arrow.comp_right, clovRRightLiftedUnitHom_right,
      ← clovRRightLiftedUnitTargetIso_hom, Iso.hom_inv_id, Functor.id_obj]

/-- The second factor belongs to the inverse image of the right class. -/
lemma clovRRightLiftedP_mem
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (R.inverseImage U) ((clovRRightLiftedP U h adj).app f) := by
  let P := StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)
  have hm : ObjectProperty.ofObj P.obj
      (CategoryTheory.Arrow.mk ((clovRRightLiftedP U h adj).app f)) :=
    (ObjectProperty.ofObj_iff _ _).mpr ⟨clovRRightLiftedTransport U h adj f,
      clovRRightLiftedTransport_obj_eq U h adj f⟩
  rw [image_clovR_rightLifted_π₁ U h] at hm
  exact hm

/-- The functorial factorization with lifted-cloven second factor induced by the unit. -/
-- Exposed because the `Z_map`, `i_app` and `p_app` statements depend on its object action.
@[expose]
noncomputable def clovRRightLiftedFactorization
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)) :
    FunctorialFactorizationData ⊤ (R.inverseImage U) where
  Z := F ⋙ StrictCategoricalPullback.π₁ U.mapArrow
    (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData) ⋙ Arrow.leftFunc
  i := clovRRightLiftedI U h adj
  p := clovRRightLiftedP U h adj
  fac := by ext f; exact clovR_rightLifted_fac_app U h adj f
  hi _ := trivial
  hp := clovRRightLiftedP_mem U h adj

/-- The middle object of the unit-induced factorization is the lifted arrow's source. -/
@[simp] lemma clovRRightLiftedFactorization_Z_obj
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedFactorization U h adj).Z.obj f =
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).obj
          (F.obj f)).left := by
  simp only [clovRRightLiftedFactorization, Functor.comp_obj,
    CategoryTheory.Arrow.leftFunc_obj]

/-- The middle-object action on squares is the lifted left component. -/
@[simp] lemma clovRRightLiftedFactorization_Z_map
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    {f g : Arrow C} (φ : f ⟶ g) : (clovRRightLiftedFactorization U h adj).Z.map φ =
      ((StrictCategoricalPullback.π₁ U.mapArrow
        (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)).map
          (F.map φ)).left := by
  simp only [clovRRightLiftedFactorization,
    Functor.comp_map, CategoryTheory.Arrow.leftFunc_map]

/-- The first factor of the packaged unit-induced factorization is `clovRRightLiftedI`. -/
@[simp] lemma clovRRightLiftedFactorization_i_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedFactorization U h adj).i.app f =
      (clovRRightLiftedI U h adj).app f := by
  simp only [clovRRightLiftedFactorization]

/-- The second factor of the packaged unit-induced factorization is `clovRRightLiftedP`. -/
@[simp] lemma clovRRightLiftedFactorization_p_app
    {F : Arrow C ⥤ StrictCategoricalPullback U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)}
    (adj : F ⊣ StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData))
    (f : Arrow C) : (clovRRightLiftedFactorization U h adj).p.app f =
      (clovRRightLiftedP U h adj).app f := by
  simp only [clovRRightLiftedFactorization]

end CategoryTheory.MorphismProperty


namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {K : Type u₁} {M : Type u₂} [Category.{v₁} K] [Category.{v₂} M]
  {L R : MorphismProperty M} (V : K ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The chosen-adjunction instance of `clovLLeftLiftedFactorization` in §4.1.2. -/
noncomputable def clovLLeftLiftedFactorizationChosen [IsLocallyPresentable.{w} K]
    [V.IsLeftAdjoint] : FunctorialFactorizationData (L.inverseImage V) ⊤ := by
  letI := isLeftAdjoint_clovL_leftLifted_π₁ V h
  exact clovLLeftLiftedFactorization V h (Adjunction.ofIsLeftAdjoint
    (StrictCategoricalPullback.π₁ V.mapArrow
      (FunctorialFactorizationData.ClovL.forget h.functorialFactorizationData)))

end CategoryTheory.MorphismProperty

namespace CategoryTheory.MorphismProperty

open TauCeti

universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} {M : Type u₂} [Category.{v₁} C] [Category.{v₂} M]
  {L R : MorphismProperty M} (U : C ⥤ M) (h : IsAccessibleWFS.{w} L R)

/-- The chosen-adjunction instance of `clovRRightLiftedFactorization` in §4.1.3. -/
noncomputable def clovRRightLiftedFactorizationChosen [IsLocallyPresentable.{w} C]
    [U.IsRightAdjoint] : FunctorialFactorizationData ⊤ (R.inverseImage U) := by
  letI := isRightAdjoint_clovR_rightLifted_π₁ U h
  exact clovRRightLiftedFactorization U h (Adjunction.ofIsRightAdjoint
    (StrictCategoricalPullback.π₁ U.mapArrow
      (FunctorialFactorizationData.ClovR.forget h.functorialFactorizationData)))

end CategoryTheory.MorphismProperty
