/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.ReducedSuspension
public import TauCeti.Topology.Category.BasedTopologicalSpace.Smash

/-!
# Suspension coordinates in smash products

The suspension coordinate can be moved out of either factor of a smash product: there are based
maps `ΣX ∧ Y → Σ(X ∧ Y)`, `[x, t] ∧ y ↦ [x ∧ y, t]`
(`TauCeti.BasedTopologicalSpace.smash.suspLeft`), and `X ∧ ΣY → Σ(X ∧ Y)`,
`x ∧ [y, t] ↦ [x ∧ y, t]` (`TauCeti.BasedTopologicalSpace.smash.suspRight`). The first has the
inverse `[x ∧ y, t] ↦ [x, t] ∧ y` (`TauCeti.BasedTopologicalSpace.smash.suspLeftInv`), and the
second is the first conjugated by the exchange of factors.

Applying the two maps to `ΣX ∧ ΣY` in the two possible orders gives two maps to `ΣΣ(X ∧ Y)`. They
differ by the exchange `[[z, s], t] ↦ [[z, t], s]` of the two suspension coordinates
(`TauCeti.BasedTopologicalSpace.suspensionSwap`,
`TauCeti.BasedTopologicalSpace.smash.map_suspRight_comp_suspLeft`). This exchange is the source of
the sign in the compatibility of products in cohomology with suspension in the second variable.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (suspensions and
  smash products).
-/

public section

noncomputable section

universe u

open CategoryTheory Topology
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace

variable {X Y Z X' Y' : BasedTopologicalSpace.{u}}

instance [UCompactlyGeneratedSpace.{u} X.carrier] :
    UCompactlyGeneratedSpace.{u} (reducedSuspension.obj X).carrier :=
  uCompactlyGeneratedSpace_of_coinduced (X := X.carrier × I)
    ReducedSuspension.isQuotientMap_mk.continuous ReducedSuspension.isQuotientMap_mk.eq_coinduced

/-- Based maps out of a suspension agree if they agree on the points `[x, t]`. -/
lemma reducedSuspension_hom_ext {f g : Hom (reducedSuspension.obj X) Z}
    (h : ∀ x t, f (ReducedSuspension.mk (x, t)) = g (ReducedSuspension.mk (x, t))) : f = g :=
  DFunLike.ext _ _ fun w ↦ by
    obtain ⟨p, rfl⟩ := ReducedSuspension.mk_surjective w
    exact h p.1 p.2

/-- The suspension of a based map, as a function on points. -/
private abbrev suspMap (f : Hom X Y) : Hom (reducedSuspension.obj X) (reducedSuspension.obj Y) :=
  reducedSuspension.map f

private lemma suspMap_mk (f : Hom X Y) (x : X.carrier) (t : I) :
    suspMap f (ReducedSuspension.mk (x, t)) = ReducedSuspension.mk (f x, t) :=
  reducedSuspension_map_apply_mk f (x, t)

/-- The based map out of a suspension given by a family of based maps `X → Z` that is continuous
in both variables and sends `X` to the basepoint at the ends of the interval. -/
private def ofSuspension (f : I → Hom X Z) (hf : Continuous fun p : X.carrier × I ↦ f p.2 p.1)
    (h : ∀ t, t = 0 ∨ t = 1 → ∀ x, f t x = Z.basepoint) : Hom (reducedSuspension.obj X) Z :=
  ⟨ReducedSuspension.lift ⟨_, hf⟩ Z.basepoint fun p hp ↦
      (mem_reducedSuspensionLocus.1 hp).elim
        (fun hx ↦ (congrArg (f p.2) hx).trans (f p.2).map_basepoint_apply) fun ht ↦ h _ ht _,
    ReducedSuspension.lift_basepoint _ _ _⟩

private lemma ofSuspension_mk (f : I → Hom X Z) (hf h) (x : X.carrier) (t : I) :
    ofSuspension f hf h (ReducedSuspension.mk (x, t)) = f t x :=
  ReducedSuspension.lift_mk _ _ _ _

private lemma mk_eq_basepoint_of_end (x : X.carrier) {t : I} (ht : t = 0 ∨ t = 1) :
    ReducedSuspension.mk (x, t) = (reducedSuspension.obj X).basepoint :=
  ReducedSuspension.mk_eq_basepoint (mem_reducedSuspensionLocus.2 (.inr ht))

/-- The based map `X → ΣX`, `x ↦ [x, t]`. -/
private def slice (X : BasedTopologicalSpace.{u}) (t : I) : Hom X (reducedSuspension.obj X) :=
  ⟨⟨fun x ↦ ReducedSuspension.mk (x, t), by fun_prop⟩, ReducedSuspension.mk_basepoint t⟩

private lemma slice_apply (x : X.carrier) (t : I) : slice X t x = ReducedSuspension.mk (x, t) :=
  rfl

/-- Continuity on `W × I` can be checked on the compactly generated product. -/
private lemma continuous_of_kelleyProd {W A : Type u} [TopologicalSpace W] [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} W] {f : W → I → A}
    (h : Continuous fun p : KelleyProd W (ULift.{u} I) ↦ f p.1 p.2.down) :
    Continuous fun p : W × I ↦ f p.1 p.2 :=
  h.comp (KelleyProd.continuous_mk continuous_fst (continuous_uliftUp.comp continuous_snd))

/-! ### Moving a suspension coordinate out of a smash product -/

namespace smash

/-- The based map `X → X ∧ Y`, `x ↦ x ∧ y`. -/
private def mkRight (X : BasedTopologicalSpace.{u}) [UCompactlyGeneratedSpace.{u} X.carrier]
    (y : Y.carrier) : Hom X (smash X Y) :=
  ⟨⟨fun x ↦ mk x y, continuous_mk continuous_id continuous_const⟩, mk_basepoint_left y⟩

private lemma mkRight_apply [UCompactlyGeneratedSpace.{u} X.carrier] (x : X.carrier)
    (y : Y.carrier) : mkRight X y x = mk x y :=
  rfl

private lemma map_mkRight_mk [UCompactlyGeneratedSpace.{u} X.carrier] (x : X.carrier) (t : I)
    (y : Y.carrier) : suspMap (mkRight X y) (ReducedSuspension.mk (x, t)) =
      ReducedSuspension.mk (mk x y, t) :=
  (suspMap_mk _ x t).trans (by rw [mkRight_apply])

/-- The map `ΣX ∧ Y → Σ(X ∧ Y)`, `[x, t] ∧ y ↦ [x ∧ y, t]`. -/
def suspLeft (X Y : BasedTopologicalSpace.{u}) [UCompactlyGeneratedSpace.{u} X.carrier] :
    Hom (smash (reducedSuspension.obj X) Y) (reducedSuspension.obj (smash X Y)) :=
  lift (fun w y ↦ suspMap (mkRight X y) w)
    ((KelleyProd.isQuotientMap_map_left (B := (reducedSuspension.obj X).carrier)
      ReducedSuspension.isQuotientMap_mk).continuous_iff.2 <| by
      refine Continuous.congr (f := fun p : KelleyProd (X.carrier × I) Y.carrier ↦
        (ReducedSuspension.mk (mk p.1.1 p.2, p.1.2) : (reducedSuspension.obj _).carrier)) ?_
          fun p ↦ (map_mkRight_mk _ _ _).symm
      exact ReducedSuspension.mk.continuous.comp ((continuous_mk
        (continuous_fst.comp KelleyProd.continuous_fst) KelleyProd.continuous_snd).prodMk
          (continuous_snd.comp KelleyProd.continuous_fst)))
    (fun y ↦ (suspMap (mkRight X y)).map_basepoint_apply)
    (fun w ↦ by
      obtain ⟨⟨x, t⟩, rfl⟩ := ReducedSuspension.mk_surjective w
      rw [map_mkRight_mk, mk_basepoint_right]
      exact ReducedSuspension.mk_basepoint t)

@[simp]
lemma suspLeft_mk [UCompactlyGeneratedSpace.{u} X.carrier] (x : X.carrier) (t : I)
    (y : Y.carrier) :
    suspLeft X Y (mk (X := reducedSuspension.obj X) (ReducedSuspension.mk (x, t)) y) =
      ReducedSuspension.mk (mk x y, t) :=
  (lift_mk _ _ _ _ _ _).trans (map_mkRight_mk x t y)

/-- The map `Σ(X ∧ Y) → ΣX ∧ Y`, `[x ∧ y, t] ↦ [x, t] ∧ y`. -/
def suspLeftInv (X Y : BasedTopologicalSpace.{u}) :
    Hom (reducedSuspension.obj (smash X Y)) (smash (reducedSuspension.obj X) Y) :=
  ofSuspension (fun t ↦ map (slice X t) (Hom.id Y))
    (continuous_of_kelleyProd (f := fun w t ↦ map (slice X t) (Hom.id Y) w) <|
      continuous_iff_comp_mk_left.2 <| by
        simp only [KelleyProd.mk_fst, KelleyProd.mk_snd, map_mk, Hom.id_apply, slice_apply]
        exact continuous_mk (ReducedSuspension.mk.continuous.comp
          ((KelleyProd.continuous_fst.comp KelleyProd.continuous_fst).prodMk
            (continuous_uliftDown.comp KelleyProd.continuous_snd)))
          (KelleyProd.continuous_snd.comp KelleyProd.continuous_fst))
    (fun t ht w ↦ by
      induction w using ind with | h x y
      rw [map_mk, slice_apply, mk_eq_basepoint_of_end x ht, mk_basepoint_left])

@[simp]
lemma suspLeftInv_mk (x : X.carrier) (y : Y.carrier) (t : I) :
    suspLeftInv X Y (ReducedSuspension.mk (mk x y, t)) =
      mk (X := reducedSuspension.obj X) (ReducedSuspension.mk (x, t)) y :=
  (ofSuspension_mk _ _ _ _ _).trans ((map_mk _ _ _ _).trans (by rw [Hom.id_apply, slice_apply]))

/-- Based maps out of `ΣX ∧ Y` agree if they agree on the points `[x, t] ∧ y`. -/
lemma suspension_hom_ext {f g : Hom (smash (reducedSuspension.obj X) Y) Z}
    (h : ∀ x t y, f (mk (X := reducedSuspension.obj X) (ReducedSuspension.mk (x, t)) y) =
      g (mk (X := reducedSuspension.obj X) (ReducedSuspension.mk (x, t)) y)) : f = g :=
  hom_ext fun w y ↦ by
    obtain ⟨p, rfl⟩ := ReducedSuspension.mk_surjective w
    exact h p.1 p.2 y

@[simp]
lemma suspLeftInv_comp_suspLeft [UCompactlyGeneratedSpace.{u} X.carrier] :
    (suspLeftInv X Y).comp (suspLeft X Y) = Hom.id _ :=
  suspension_hom_ext fun x t y ↦ by simp

@[simp]
lemma suspLeft_comp_suspLeftInv [UCompactlyGeneratedSpace.{u} X.carrier] :
    (suspLeft X Y).comp (suspLeftInv X Y) = Hom.id _ :=
  reducedSuspension_hom_ext fun w t ↦ by
    induction w using ind
    simp

/-- The map `ΣX ∧ Y → Σ(X ∧ Y)` is natural. -/
lemma suspLeft_comp_map [UCompactlyGeneratedSpace.{u} X.carrier]
    [UCompactlyGeneratedSpace.{u} X'.carrier] (f : Hom X X') (g : Hom Y Y') :
    (suspLeft X' Y').comp (map (reducedSuspension.map f) g) =
      Hom.comp (reducedSuspension.map (map f g)) (suspLeft X Y) :=
  suspension_hom_ext fun x t y ↦ by
    -- Both sides send `[x, t] ∧ y` to `[f x ∧ g y, t]`.
    have h₁ : map (suspMap f) g
          (mk (X := reducedSuspension.obj X) (ReducedSuspension.mk (x, t)) y) =
        mk (X := reducedSuspension.obj X') (ReducedSuspension.mk (f x, t)) (g y) :=
      (map_mk _ _ _ _).trans (congrArg (mk · (g y)) (suspMap_mk f x t))
    refine (Hom.comp_apply _ _ _).trans ((congrArg (suspLeft X' Y') h₁).trans ?_)
    refine (suspLeft_mk _ _ _).trans (.trans ?_ (Hom.comp_apply _ _ _).symm)
    rw [suspLeft_mk]
    exact ((suspMap_mk (map f g) (mk x y) t).trans (by rw [map_mk])).symm

/-- The map `X ∧ ΣY → Σ(X ∧ Y)`, `x ∧ [y, t] ↦ [x ∧ y, t]`. -/
@[expose] def suspRight (X Y : BasedTopologicalSpace.{u})
    [UCompactlyGeneratedSpace.{u} Y.carrier] :
    Hom (smash X (reducedSuspension.obj Y)) (reducedSuspension.obj (smash X Y)) :=
  (Hom.comp (reducedSuspension.map (swap Y X)) (suspLeft Y X)).comp (swap X _)

@[simp]
lemma suspRight_mk [UCompactlyGeneratedSpace.{u} Y.carrier] (x : X.carrier) (y : Y.carrier)
    (t : I) : suspRight X Y (mk (Y := reducedSuspension.obj Y) x (ReducedSuspension.mk (y, t))) =
      ReducedSuspension.mk (mk x y, t) := by
  simp only [suspRight, Hom.comp_apply, swap_mk, suspLeft_mk]
  exact (suspMap_mk (swap Y X) (mk y x) t).trans (by rw [swap_mk])

end smash

/-! ### The exchange of two suspension coordinates -/

/-- The exchange of the two coordinates of a double suspension, `[[x, s], t] ↦ [[x, t], s]`. -/
def suspensionSwap (X : BasedTopologicalSpace.{u}) [UCompactlyGeneratedSpace.{u} X.carrier] :
    Hom (reducedSuspension.obj (reducedSuspension.obj X))
      (reducedSuspension.obj (reducedSuspension.obj X)) :=
  ofSuspension (fun t ↦ suspMap (slice X t))
    (continuous_of_kelleyProd (f := fun w t ↦ suspMap (slice X t) w) <|
      (KelleyProd.isQuotientMap_map_left (B := (reducedSuspension.obj X).carrier)
        ReducedSuspension.isQuotientMap_mk).continuous_iff.2 <| by
      refine Continuous.congr (f := fun p : KelleyProd (X.carrier × I) (ULift.{u} I) ↦
        (ReducedSuspension.mk (ReducedSuspension.mk (p.1.1, p.2.down), p.1.2) :
          (reducedSuspension.obj (reducedSuspension.obj X)).carrier)) ?_
          fun p ↦ (suspMap_mk (slice X p.2.down) p.1.1 p.1.2).symm
      have h : Continuous fun p : KelleyProd (X.carrier × I) (ULift.{u} I) ↦ p.2.down :=
        continuous_uliftDown.comp KelleyProd.continuous_snd
      exact ReducedSuspension.mk.continuous.comp ((ReducedSuspension.mk.continuous.comp
        ((continuous_fst.comp KelleyProd.continuous_fst).prodMk h)).prodMk
          (continuous_snd.comp KelleyProd.continuous_fst)))
    (fun t ht w ↦ by
      obtain ⟨⟨x, s⟩, rfl⟩ := ReducedSuspension.mk_surjective w
      refine (suspMap_mk (slice X t) x s).trans ?_
      rw [slice_apply, mk_eq_basepoint_of_end x ht]
      exact ReducedSuspension.mk_basepoint s)

@[simp]
lemma suspensionSwap_mk [UCompactlyGeneratedSpace.{u} X.carrier] (x : X.carrier) (s t : I) :
    suspensionSwap X (ReducedSuspension.mk (X := (reducedSuspension.obj X).carrier)
      (ReducedSuspension.mk (x, s), t)) =
      ReducedSuspension.mk (X := (reducedSuspension.obj X).carrier)
        (ReducedSuspension.mk (x, t), s) :=
  (ofSuspension_mk _ _ _ _ _).trans (suspMap_mk (slice X t) x s)

/-- Moving the two coordinates out of `ΣX ∧ ΣY` in the two possible orders gives maps to
`ΣΣ(X ∧ Y)` which differ by the exchange of the coordinates. -/
lemma smash.map_suspRight_comp_suspLeft [UCompactlyGeneratedSpace.{u} X.carrier]
    [UCompactlyGeneratedSpace.{u} Y.carrier] :
    Hom.comp (reducedSuspension.map (smash.suspRight X Y))
        (smash.suspLeft X (reducedSuspension.obj Y)) =
      ((suspensionSwap (smash X Y)).comp (reducedSuspension.map (smash.suspLeft X Y))).comp
        (smash.suspRight (reducedSuspension.obj X) Y) :=
  smash.suspension_hom_ext fun x s w ↦ by
    obtain ⟨⟨y, t⟩, rfl⟩ := ReducedSuspension.mk_surjective w
    -- Both sides send `[x, s] ∧ [y, t]` to `[[x ∧ y, t], s]`.
    refine (Hom.comp_apply _ _ _).trans ((congrArg (suspMap (smash.suspRight X Y))
      (smash.suspLeft_mk x s _)).trans ((suspMap_mk _ _ _).trans ?_))
    refine .trans ?_ (((Hom.comp_apply _ _ _).trans (congrArg (Hom.comp _ _)
      (smash.suspRight_mk _ y t))).trans ((Hom.comp_apply _ _ _).trans (congrArg
        (suspensionSwap (smash X Y)) (suspMap_mk (smash.suspLeft X Y) _ t)))).symm
    rw [smash.suspRight_mk, smash.suspLeft_mk]
    exact (suspensionSwap_mk _ _ _).symm

end TauCeti.BasedTopologicalSpace
