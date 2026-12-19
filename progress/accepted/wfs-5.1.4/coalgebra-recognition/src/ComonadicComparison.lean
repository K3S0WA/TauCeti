/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import ComonadicAWFS

/-!
# Original raw identity and composition comparisons

The comparison from original structured arrows is an actual exact-arrow coalgebra by transport
along the original-to-raw comonad isomorphism.  Identity follows from the source cell.  Binary
composition is identified through the genuine original composite iso, the strict precomposite
calculation, and boundary-cast strictness of complete coalgebras.
-/

@[expose] public section

universe s v u w

namespace CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition

open CategoryTheory
open CategoryTheory.Comonad
open CategoryTheory.MorphismProperty.FunctorialFactorizationData
open TauCeti StrictDoubleCategory DoubleCategoryStruct

variable {C : Type u} (H : Category.{v} C) (V : Category.{w} C)
  {D : StrictDoubleCategory.{s} C H V}
  (U : StrictDoubleFunctor D (@commutativeSquares C H))

local instance : Category.{max v s} (VerticalArrow D) := verticalArrowCategory (D := D)

/-- A coalgebra iso whose carrier map is an equality cast forces strict coalgebra equality. -/
theorem coalgebra_eq_of_iso_eqToHom {B : Type u} [Category.{v} B] {T : Comonad B}
    {a b : T.Coalgebra} (i : a ≅ b) (hA : a.A = b.A)
    (hi : i.hom.f = eqToHom hA) : a = b := by
  refine coalgebraExt hA ?_
  cases a
  cases b
  cases hA
  dsimp at hi ⊢
  have h := i.hom.h
  rw [hi, Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

/-- An arrow-coalgebra iso with equality-cast components is strict. -/
theorem coalgebra_eq_of_arrow_iso_boundary_casts {T : Comonad (CArrow H)}
    {a b : T.Coalgebra} (i : a ≅ b) (hL : a.A.left = b.A.left)
    (hR : a.A.right = b.A.right) (hiL : i.hom.f.left = Hcast H hL)
    (hiR : i.hom.f.right = Hcast H hR) : a = b := by
  let _ : Category.{v} C := H
  have hA : a.A = b.A := by
    apply Arrow.ext hL hR
    apply (cancel_mono (@eqToHom C H.toCategoryStruct _ _ hR)).1
    have hw := i.hom.f.w
    rw [hiL, hiR] at hw
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hw.symm
  apply coalgebra_eq_of_iso_eqToHom i hA
  apply Arrow.hom_ext
  · rw [hiL, Arrow.eqToHom_left]
  · rw [hiR, Arrow.eqToHom_right]

/-- Equality of ordinary-arrow indices and complete carriers gives heterogeneous equality. -/
theorem coalgebraOn_heq_of_toCoalgebra {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    {K : @FactorizationComonad C H L R G} {X Y : C}
    {f g : Edge H X Y} {a : FactorizationComonad.CoalgebraOn K f}
    {b : FactorizationComonad.CoalgebraOn K g}
    (hfg : f = g) (h : a.toCoalgebra = b.toCoalgebra) : a ≍ b := by
  cases hfg
  apply heq_of_eq
  apply coalgebraOn_ext_str H
  exact eq_of_heq (congr_arg_heq (fun z : K.toComonad.Coalgebra => z.a) h)

namespace ComonadicPresentation

variable {F : CArrow H ⥤ VerticalArrow D}
  (P : ComonadicPresentation (D := D) H V U F)

/-- Bundle a vertical edge as an object of the total vertical-arrow category. -/
abbrev originalEdgeArrow {X Y : C} (f : Edge V X Y) : VerticalArrow D where
  src := X
  tgt := Y
  hom := f

/-- The strict co-EM comparison coalgebra on the actual concrete carrier. -/
abbrev originalComparisonCoalgebra (f : VerticalArrow D) : P.adj.toComonad.Coalgebra :=
  (Comonad.comparison P.adj).obj f

/-- Transport that complete coalgebra to a raw first-factor comonad. -/
noncomputable def rawComparisonCoalgebra {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    (f : VerticalArrow D) : K.toComonad.Coalgebra :=
  transportCoalgebra e (P.originalComparisonCoalgebra H V U f)

/-- The raw comparison as an indexed first-factor coalgebra. -/
noncomputable def originalComparisonVertical {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    (f : VerticalArrow D) : FactorizationComonad.VerticalArrow K (U.obj f.src) (U.obj f.tgt) where
  hom := U.vMap f.hom
  coalgebra := {
    str := (P.rawComparisonCoalgebra H V U K e f).a
    counit := (P.rawComparisonCoalgebra H V U K e f).counit
    coassoc := (P.rawComparisonCoalgebra H V U K e f).coassoc }

/-- Untransporting the raw comparison recovers the original comparison coalgebra. -/
theorem originalCoalgebra_comparisonVertical {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    (f : VerticalArrow D) :
    P.originalCoalgebra H V U K e (P.originalComparisonVertical H V U K e f).coalgebra =
      P.originalComparisonCoalgebra H V U f := by
  exact untransport_transport e (P.originalComparisonCoalgebra H V U f)

/-- Any exact coalgebra on an identity arrow is the selected vertical identity. -/
theorem identityCoalgebraOn_unique {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X : C} (a : FactorizationComonad.CoalgebraOn K (Hid H X)) :
    a = (P.normalizedVerticalComposition H V U K e).id X := by
  let _ : Category.{v} C := H
  let Vc := P.normalizedVerticalComposition H V U K e
  have hc := (Vc.source a).h
  have hs : (Arrow.homMk (𝟙 X) (𝟙 X) (by simp [Hid]) :
      @Arrow.mk C H _ _ (Hid H X) ⟶ @Arrow.mk C H _ _ (Hid H X)) =
      𝟙 (@Arrow.mk C H _ _ (Hid H X)) := by
    apply Arrow.hom_ext <;> simp
  erw [hs, K.toComonad.map_id, Category.id_comp, Category.comp_id] at hc
  exact coalgebraOn_ext_str H hc.symm

/-- An indexed coalgebra with identity underlying arrow is the vertical identity. -/
theorem verticalIdentity_unique {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X : C} (a : FactorizationComonad.VerticalArrow K X X)
    (ha : a.hom = Hid H X) :
    a = (P.normalizedVerticalComposition H V U K e).idArrow X := by
  cases a with
  | mk hom coalgebra =>
    cases ha
    apply verticalArrow_ext H (a := ⟨Hid H X, coalgebra⟩)
      (b := (P.normalizedVerticalComposition H V U K e).idArrow X) rfl
    apply heq_of_eq
    exact P.identityCoalgebraOn_unique H V U K e coalgebra

/-- The original vertical identity compares to the normalized nullary operation. -/
theorem comparisonVertical_id {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad) (X : C) :
    P.originalComparisonVertical H V U K e (VerticalArrow.id X) =
      (P.normalizedVerticalComposition H V U K e).idArrow (U.obj X) :=
  P.verticalIdentity_unique H V U K e _ (U.vMap_id X)

/-- Precomposition respects strict equality of both complete coalgebra inputs. -/
theorem precomposite_congr {a a' b b' : P.adj.toComonad.Coalgebra}
    (ha : a = a') (hb : b = b') (hab : a.A.right = b.A.left)
    (hab' : a'.A.right = b'.A.left) :
    P.precomposite H V U a b hab = P.precomposite H V U a' b' hab' := by
  cases ha
  cases hb
  rfl

/-- Vertical pasting respects equality of both structured-arrow inputs. -/
theorem verticalPaste_congr {x y x' y' : VerticalArrow D}
    (hx : x = x') (hy : y = y') (h : x.tgt = y.src) (h' : x'.tgt = y'.src) :
    verticalPaste H V x y h = verticalPaste H V x' y' h' := by
  cases hx
  cases hy
  rfl

/-- On composable edges, midpoint-transported pasting is ordinary vertical composition. -/
theorem verticalPaste_edges {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) (h : Y = Y) :
    verticalPaste (D := D) H V (originalEdgeArrow (D := D) H V f)
      (originalEdgeArrow (D := D) H V g) h = originalEdgeArrow H V (edgeComp V f g) := by
  have hh : h = rfl := Subsingleton.elim _ _
  cases hh
  simp [verticalPaste, Vcast, edgeComp]

/-- The precomposite of two original comparison coalgebras is their actual vertical composite. -/
theorem precomposite_comparison {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.precomposite H V U (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V f))
      (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V g)) rfl =
        originalEdgeArrow H V (edgeComp V f g) := by
  let hmid := P.precompose H V U (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V f))
    (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V g)) rfl
  exact (precomposite_eq_verticalPaste H V U P
    (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V f))
    (P.originalComparisonCoalgebra H V U (originalEdgeArrow H V g)) rfl).trans
    ((verticalPaste_congr H V
      (P.comparison_inverse_obj H V U (originalEdgeArrow H V f))
      (P.comparison_inverse_obj H V U (originalEdgeArrow H V g)) hmid rfl).trans
        (verticalPaste_edges H V f g rfl))

/-- The exact-carrier original composite is strictly the comparison of its precomposite. -/
theorem originalComposite_eq_comparison_precomposite
    {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X Y Z : C} {f : Edge H X Y} {g : Edge H Y Z}
    (a : @FactorizationComonad.CoalgebraOn C H L R G K X Y f)
    (b : @FactorizationComonad.CoalgebraOn C H L R G K Y Z g) :
    P.originalComposite H V U K e a b =
      (Comonad.comparison P.adj).obj
        (P.precomposite H V U
          (P.originalCoalgebra H V U K e a) (P.originalCoalgebra H V U K e b) rfl) := by
  let hL := congrArg Arrow.left (P.inverseCarrier H V U (P.originalCoalgebra H V U K e a))
  let hR := congrArg Arrow.right (P.inverseCarrier H V U (P.originalCoalgebra H V U K e b))
  exact (coalgebra_eq_of_arrow_iso_boundary_casts H
    (P.originalCompositeIso H V U K e a b) hL hR
    (P.originalCompositeIso_hom_left H V U K e a b)
    (P.originalCompositeIso_hom_right H V U K e a b)).symm

/-- The chosen original composite of comparison inputs is the actual vertical comparison. -/
theorem originalComposite_comparison {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalComposite H V U K e
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra =
      P.originalComparisonCoalgebra H V U (originalEdgeArrow H V (edgeComp V f g)) := by
  have hpre := (precomposite_congr H V U P
    (originalCoalgebra_comparisonVertical H V U P K e (originalEdgeArrow H V f))
    (originalCoalgebra_comparisonVertical H V U P K e (originalEdgeArrow H V g)) rfl rfl).trans
      (precomposite_comparison H V U P f g)
  exact (P.originalComposite_eq_comparison_precomposite H V U K e
    (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
    (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra).trans
      (congrArg (fun x : VerticalArrow D => (Comonad.comparison P.adj).obj x) hpre)

/-- The normalized composite on comparison inputs has the raw comparison's complete coalgebra. -/
theorem normalizedComposite_comparison_toCoalgebra
    {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    (P.normalizedComposite H V U K e
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra).toCoalgebra =
      (P.originalComparisonVertical H V U K e
        (originalEdgeArrow H V (edgeComp V f g))).toCoalgebra := by
  have hu : untransportCoalgebra e (P.normalizedComposite H V U K e
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra).toCoalgebra =
      untransportCoalgebra e
        (P.originalComparisonVertical H V U K e
          (originalEdgeArrow H V (edgeComp V f g))).toCoalgebra := by
    rw [show untransportCoalgebra e
      (P.originalComparisonVertical H V U K e
        (originalEdgeArrow H V (edgeComp V f g))).toCoalgebra =
        P.originalComparisonCoalgebra H V U (originalEdgeArrow H V (edgeComp V f g)) from
      P.originalCoalgebra_comparisonVertical H V U K e (originalEdgeArrow H V (edgeComp V f g))]
    change P.originalCoalgebra H V U K e (P.normalizedComposite H V U K e
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra) =
        P.originalComparisonCoalgebra H V U (originalEdgeArrow H V (edgeComp V f g))
    exact (P.originalCoalgebra_normalizedComposite H V U K e
      (f := U.vMap (originalEdgeArrow H V f).hom) (g := U.vMap (originalEdgeArrow H V g).hom)
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f)).coalgebra
      (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)).coalgebra).trans
        (P.originalComposite_comparison H V U K e f g)
  have h := congrArg (transportCoalgebra e) hu
  simpa only [transport_untransport] using h

/-- The original vertical composite compares to the normalized binary operation. -/
theorem comparisonVertical_comp {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalComparisonVertical H V U K e (originalEdgeArrow H V (edgeComp V f g)) =
      (P.normalizedVerticalComposition H V U K e).compArrow
        (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f))
        (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g)) := by
  apply verticalArrow_ext H (U.vMap_comp f g)
  apply coalgebraOn_heq_of_toCoalgebra H (U.vMap_comp f g)
  exact (P.normalizedComposite_comparison_toCoalgebra H V U K e f g).symm

/-- The concrete raw identity comparison for the top-source reconstruction. -/
theorem topSourceComparisonVertical_id (X : C) :
    P.originalComparisonVertical H V U (P.topSourceComonad H V U) (P.topSourceIso H V U)
      (VerticalArrow.id X) =
      (P.topSourceVerticalComposition H V U).idArrow (U.obj X) :=
  P.comparisonVertical_id H V U (P.topSourceComonad H V U) (P.topSourceIso H V U) X

/-- The concrete raw binary comparison for the top-source reconstruction. -/
theorem topSourceComparisonVertical_comp {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalComparisonVertical H V U (P.topSourceComonad H V U) (P.topSourceIso H V U)
      (originalEdgeArrow H V (edgeComp V f g)) =
      (P.topSourceVerticalComposition H V U).compArrow
        (P.originalComparisonVertical H V U (P.topSourceComonad H V U) (P.topSourceIso H V U)
          (originalEdgeArrow H V f))
        (P.originalComparisonVertical H V U (P.topSourceComonad H V U) (P.topSourceIso H V U)
          (originalEdgeArrow H V g)) :=
  P.comparisonVertical_comp H V U (P.topSourceComonad H V U) (P.topSourceIso H V U) f g

/-- Convert an original structured vertical arrow to the reconstructed coalgebra arrows. -/
noncomputable def originalForwardVertical {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    (f : VerticalArrow D) :
    CoalgebraArrow (P.normalizedVerticalComposition H V U K e).toAlgebraicWFS
      (U.obj f.src) (U.obj f.tgt) :=
  FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical
    (P.normalizedVerticalComposition H V U K e) (P.originalComparisonVertical H V U K e f)

/-- The raw identity comparison upgrades to the reconstructed identity. -/
theorem forwardVertical_id {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad) (X : C) :
    P.originalForwardVertical H V U K e (VerticalArrow.id X) =
      CoalgebraArrow.identityCoalgebra
        (P.normalizedVerticalComposition H V U K e).toAlgebraicWFS (U.obj X) := by
  change FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical
    (P.normalizedVerticalComposition H V U K e)
    (P.originalComparisonVertical H V U K e (VerticalArrow.id X)) = _
  rw [P.comparisonVertical_id]
  exact FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedCoalgebra_identity
    (P.normalizedVerticalComposition H V U K e) (U.obj X)

/-- The raw binary comparison upgrades to reconstructed vertical composition. -/
theorem forwardVertical_comp {L R : @MorphismProperty C H.toCategoryStruct}
    {G : @FunctorialFactorizationData C H L R}
    (K : @FactorizationComonad C H L R G) (e : P.adj.toComonad ≅ K.toComonad)
    {X Y Z : C} (f : Edge V X Y) (g : Edge V Y Z) :
    P.originalForwardVertical H V U K e (originalEdgeArrow H V (edgeComp V f g)) =
      CoalgebraArrow.comp (P.normalizedVerticalComposition H V U K e).toAlgebraicWFS
        (P.originalForwardVertical H V U K e (originalEdgeArrow H V f))
        (P.originalForwardVertical H V U K e (originalEdgeArrow H V g)) := by
  change FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical
    (P.normalizedVerticalComposition H V U K e)
    (P.originalComparisonVertical H V U K e (originalEdgeArrow H V (edgeComp V f g))) = _
  rw [P.comparisonVertical_comp]
  exact FactorizationComonad.VerticalComposition.RoundTrip.toReconstructedVertical_comp
    (P.normalizedVerticalComposition H V U K e)
    (P.originalComparisonVertical H V U K e (originalEdgeArrow H V f))
    (P.originalComparisonVertical H V U K e (originalEdgeArrow H V g))

end ComonadicPresentation
end CategoryTheory.MorphismProperty.AlgebraicWFS.CoalgebraStrictRecognition
