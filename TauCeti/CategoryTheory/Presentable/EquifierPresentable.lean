/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.Equifier
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
public import Mathlib.CategoryTheory.SmallObject.Iteration.ExtendToSucc
public import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone

/-!
# Presentable factorization through an equifier

For a regular `κ` and an arbitrary infinite `lam < κ`, a map from a `κ`-presentable object to an
object of an equifier factors through an object of the equifier that is `κ`-presentable in the
ambient category. The proof uses the dense `κ`-filtered costructured-arrow presentation, chooses
successive stages that equalize the two natural transformations, and takes the colimit of the
resulting `lam`-chain. Intermediate limit stages need only filtered cocones; no intermediate
colimit assumption is introduced.

## Main results

* `CategoryTheory.EquifierPresentable.PresentableFactorization`: the named factorization data.
* `CategoryTheory.EquifierPresentable.factorization`: the explicit equalizing-chain construction.
* `CategoryTheory.EquifierPresentable.exists_presentable_factorization`: the short existential
  corollary, AccessibleLimits §1.2.3.

Only the source functor is assumed to preserve `κ`-presentable objects.

## References

* L. Positselski, *Notes on limits of accessible categories*, Proposition 3.2, pp. 7--8.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L}
  (κ : Cardinal.{w}) [Fact κ.IsRegular]

private lemma exists_equalizing_successor_aux
    [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    (φ ψ : F ⟶ G) (X : K) (hX : equifier φ ψ X)
    (T : CostructuredArrow (isCardinalPresentable K κ).ι X) :
    ∃ (T' : CostructuredArrow (isCardinalPresentable K κ).ι X) (a : T ⟶ T'),
      φ.app T.left.obj ≫ G.map a.left.hom = ψ.app T.left.obj ≫ G.map a.left.hom := by
  let O := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O.ι X) := isFiltered_of_isCardinalFiltered _ κ
  let hK := O.ι.denseAt X
  have : PreservesColimitsOfShape (CostructuredArrow O.ι X) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hG := isColimitOfPreserves G hK
  obtain ⟨T', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hG
    (φ.app T.left.obj) (ψ.app T.left.obj) (by
      dsimp
      simp only [Category.id_comp]
      calc
        φ.app T.left.obj ≫ G.map T.hom = F.map T.hom ≫ φ.app X := by
          simpa only [ObjectProperty.ι_obj, Functor.const_obj_obj] using
            (φ.naturality T.hom).symm
        _ = F.map T.hom ≫ ψ.app X := by rw [eq_of_mem_equifier hX]
        _ = ψ.app T.left.obj ≫ G.map T.hom := by
          simpa only [ObjectProperty.ι_obj, Functor.const_obj_obj] using ψ.naturality T.hom)
  exact ⟨T', a, ha⟩

namespace EquifierPresentable

variable (φ ψ : F ⟶ G) (X : K) (Λ : Type*) [LinearOrder Λ] [SuccOrder Λ]

/-- The canonical category of `κ`-presentable objects over `X`. -/
abbrev Over : Type _ := CostructuredArrow (isCardinalPresentable K κ).ι X

/-- A morphism whose postcomposition equalizes the two components. -/
def EqualizingStep : MorphismProperty (Over κ X) :=
  fun {T _T'} a ↦ φ.app T.left.obj ≫ G.map a.left.hom = ψ.app T.left.obj ≫ G.map a.left.hom

/-- Membership in `EqualizingStep` is the defining component equation. -/
lemma equalizingStep_iff {T T' : Over κ X} (a : T ⟶ T') :
    EqualizingStep κ φ ψ (X := X) a ↔
      φ.app T.left.obj ≫ G.map a.left.hom = ψ.app T.left.obj ≫ G.map a.left.hom :=
  Iff.rfl

/-- Introduce an equalizing step from its defining equation. -/
lemma mem_equalizingStep {T T' : Over κ X} (a : T ⟶ T')
    (h : φ.app T.left.obj ≫ G.map a.left.hom = ψ.app T.left.obj ≫ G.map a.left.hom) :
    EqualizingStep κ φ ψ (X := X) a :=
  h

/-- Extract the defining equation of an equalizing step. -/
lemma eq_of_mem_equalizingStep {T T' : Over κ X} {a : T ⟶ T'}
    (h : EqualizingStep κ φ ψ (X := X) a) :
    φ.app T.left.obj ≫ G.map a.left.hom = ψ.app T.left.obj ≫ G.map a.left.hom :=
  h

/-- Choose a later presentable stage that equalizes the two components. -/
lemma exists_equalizing_successor [IsCardinalAccessibleCategory K κ]
    [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    (hX : equifier φ ψ X) (T : Over κ X) :
    ∃ (T' : Over κ X) (a : T ⟶ T'), EqualizingStep κ φ ψ (X := X) a := by
  obtain ⟨T', a, ha⟩ := exists_equalizing_successor_aux κ φ ψ X hX T
  exact ⟨T', a, mem_equalizingStep κ φ ψ (X := X) a ha⟩

/-- A partial chain with an equalization equation at every successor step. -/
@[ext]
structure PartialChain (i : Λ) where
  ξ : Set.Iic i ⥤ Over κ X
  eq_succ (j : Λ) (hj : j < i) :
    EqualizingStep κ φ ψ (X := X) (ξ.map (homOfLE (Order.le_succ j) :
      (⟨j, hj.le⟩ : Set.Iic i) ⟶ ⟨Order.succ j, Order.succ_le_of_lt hj⟩))

namespace PartialChain

variable {φ ψ X Λ}

/-- Restrict a partial chain to an initial interval. -/
@[implicit_reducible]
def trunc {i i' : Λ} (hii' : i ≤ i') (b : PartialChain κ φ ψ X Λ i') :
    PartialChain κ φ ψ X Λ i where
  ξ := SmallObject.restrictionLE b.ξ hii'
  eq_succ j hj := by
    simpa only [SmallObject.restrictionLE_obj, SmallObject.restrictionLE_map] using
      b.eq_succ j (hj.trans_le hii')

/-- Partial chains and their restrictions, as a presheaf of types. -/
abbrev functor : Λᵒᵖ ⥤ Type _ where
  obj i := PartialChain κ φ ψ X Λ i.unop
  map f := TypeCat.ofHom <| trunc κ (leOfHom f.unop)

/-- The constant partial chain at the bottom stage. -/
noncomputable def mkBot [OrderBot Λ] (T : Over κ X) : PartialChain κ φ ψ X Λ (⊥ : Λ) where
  ξ := (Functor.const _).obj T
  eq_succ j hj := by simp at hj

/-- Extend a partial chain by a chosen equalizing successor. -/
noncomputable def extendSucc {i : Λ} (hi : ¬ IsMax i) (b : PartialChain κ φ ψ X Λ i)
    (T : Over κ X) (a : b.ξ.obj ⟨i, le_rfl⟩ ⟶ T)
    (ha : EqualizingStep κ φ ψ (X := X) a) :
    PartialChain κ φ ψ X Λ (Order.succ i) where
  ξ := SmallObject.SuccStruct.extendToSucc hi b.ξ a
  eq_succ j hj := by
    rw [Order.lt_succ_iff_of_not_isMax hi] at hj
    obtain hj | rfl := hj.lt_or_eq
    · have h := b.eq_succ j hj
      have e := SmallObject.SuccStruct.arrowMap_extendToSucc hi b.ξ a j (Order.succ j)
        (Order.le_succ j) (Order.succ_le_of_lt hj)
      simp only [SmallObject.SuccStruct.arrowMap] at e
      rw [← (EqualizingStep κ φ ψ (X := X)).arrow_mk_mem_toSet_iff] at h ⊢
      rwa [e]
    · have e := SmallObject.SuccStruct.arrowSucc_extendToSucc hi b.ξ a
      simp only [SmallObject.SuccStruct.arrowSucc, SmallObject.SuccStruct.arrowMap] at e
      rw [← (EqualizingStep κ φ ψ (X := X)).arrow_mk_mem_toSet_iff]
      rwa [e]

/-- The successor extension restricts to the original partial chain. -/
lemma trunc_extendSucc {i : Λ} (hi : ¬ IsMax i) (b : PartialChain κ φ ψ X Λ i)
    (T : Over κ X) (a : b.ξ.obj ⟨i, le_rfl⟩ ⟶ T)
    (ha : EqualizingStep κ φ ψ (X := X) a) :
    (b.extendSucc κ hi T a ha).trunc κ (Order.le_succ i) = b := by
  apply PartialChain.ext
  refine Functor.ext (fun ⟨j, hj⟩ ↦ ?_) (fun ⟨j, hj⟩ ⟨k, hk⟩ f ↦ ?_)
  · exact SmallObject.SuccStruct.extendToSucc_obj_eq hi b.ξ a j hj
  · have h := SmallObject.SuccStruct.arrowMap_extendToSucc hi b.ξ a j k (leOfHom f) hk
    obtain ⟨hX, _hY, hm⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    -- Expose only `restrictionLE`; the whole-arrow lemma already handles all endpoint transports.
    change (SmallObject.SuccStruct.extendToSucc hi b.ξ a).map (homOfLE (leOfHom f)) = _
    exact hm

local macro "valid" : tactic =>
  `(tactic| grind (ematch := 3) (gen := 3)
    +order -ext -etaStruct -extAll -ring +lia -inj -ac -funCC -linarith -mbtc only
      [Subtype.mk_le_mk, Subtype.mk_lt_mk, Order.le_succ_iff_eq_or_le, Order.lt_succ_iff,
        Set.mem_Iic, Set.mem_Iio, Order.IsSuccLimit.succ_lt, → Order.succ_lt_succ,
        → bot_unique, not_lt_bot])

local macro "iio% " i:term:max j:term:max : term =>
  `((⟨$i, by valid⟩ : Set.Iio $j))
local macro "iic% " i:term:max j:term:max : term =>
  `((⟨$i, by valid⟩ : Set.Iic $j))

variable (φ ψ X Λ)

/-- A strictly compatible family of partial chains below `j`. -/
@[implicit_reducible]
def ISeg (j : Λ) : Type _ :=
  ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙
    PartialChain.functor κ (φ := φ) (ψ := ψ) (X := X) (Λ := Λ)).sections

namespace ISeg

open Opposite

variable {κ φ ψ X Λ} {j : Λ}

nonrec def val (S : ISeg κ φ ψ X Λ j) (t : Λ) (ht : t < j := by valid) :
    PartialChain κ φ ψ X Λ t :=
  S.val (op <| iio% t j)

lemma prop (S : ISeg κ φ ψ X Λ j) (t t' : Λ)
    (ht : t ≤ t' := by valid) (ht' : t' < j := by valid) :
    PartialChain.trunc κ ht (S.val t') = S.val t :=
  S.property (homOfLE ht : (iio% t j) ⟶ (iio% t' j)).op

abbrev ξ' (S : ISeg κ φ ψ X Λ j) (t : Set.Iio j) : Over κ X :=
  (S.val t).ξ.obj (iic% t.val t.val)

abbrev ξ'ObjIso (S : ISeg κ φ ψ X Λ j) (i k : Λ) (hi : i ≤ k) (hij : k < j) :
    S.ξ' (iio% i j) ≅ (S.val k).ξ.obj (iic% i k) :=
  eqToIso <| congr($(S.prop i k hi hij).ξ.obj _).symm

/-- Extract the top objects of a compatible family of partial chains. -/
@[implicit_reducible]
def ξ (S : ISeg κ φ ψ X Λ j) : Set.Iio j ⥤ Over κ X where
  obj t := S.ξ' t
  map {s t} f :=
    (S.ξ'ObjIso s.val t.val (leOfHom f) t.property).hom ≫
      (S.val t).ξ.map (homOfLE (leOfHom f)) ≫
      (S.ξ'ObjIso t.val t.val le_rfl t.property).inv
  map_comp {u v w} f g := by
    have h := (S.val w).ξ.map_comp
      (homOfLE (leOfHom f : ⟨u, by simpa using (leOfHom (f ≫ g))⟩ ≤
        ⟨v, by simpa using leOfHom g⟩))
      (homOfLE (leOfHom g : (⟨v, by simpa using leOfHom g⟩ : Set.Iic w.val) ≤
        iic% w.val w.val))
    simp only [homOfLE_comp] at h
    simp [ξ'ObjIso, ξ', Set.Iio, h,
      Functor.congr_hom congr($(S.prop v.val w.val (leOfHom g) w.prop).ξ).symm, trunc]

lemma ξ_obj_eq (S : ISeg κ φ ψ X Λ j) (i k : Λ)
    (hi : i ≤ k := by valid) (hij : k < j := by valid) :
    S.ξ.obj (iio% i j) = (S.val k).ξ.obj (iic% i k) :=
  congr($(S.property (homOfLE hi : iio% i j ⟶ iio% k j).op).ξ.obj (iic% i i)).symm

def ξObjIso (S : ISeg κ φ ψ X Λ j) (i k : Λ)
    (hi : i ≤ k := by valid) (hij : k < j := by valid) :
    S.ξ.obj (iio% i j) ≅ (S.val k).ξ.obj (iic% i k) :=
  eqToIso <| S.ξ_obj_eq i k hi hij

lemma ξ_map_eq (S : ISeg κ φ ψ X Λ j) (i i' i'' : Λ)
    (hi : i ≤ i' := by valid) (hi' : i' ≤ i'' := by valid)
    (hi'' : i'' < j := by valid) :
    S.ξ.map (homOfLE hi : iio% i j ⟶ iio% i' j) =
    (S.ξObjIso ..).hom ≫
      (S.val i'').ξ.map (homOfLE hi : iic% i i'' ⟶ iic% i' i'') ≫
      (S.ξObjIso ..).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Eq.comm]
  have := Functor.congr_hom
    congr($(S.prop i' i'' hi' hi'').ξ).symm (homOfLE hi : iic% i i' ⟶ iic% i' i')
  simp [ξ, this, ξObjIso, eqToIso, trunc]

/-- Whole-arrow comparison with any sufficiently large stage. -/
lemma arrow_map_eq (S : ISeg κ φ ψ X Λ j) (i i' i'' : Λ)
    (hi : i ≤ i' := by valid) (hi' : i' ≤ i'' := by valid)
    (hi'' : i'' < j := by valid) :
    Arrow.mk (S.ξ.map (homOfLE hi : iio% i j ⟶ iio% i' j)) =
      Arrow.mk ((S.val i'').ξ.map (homOfLE hi : iic% i i'' ⟶ iic% i' i'')) := by
  apply Arrow.ext (S.ξ_obj_eq i i'' (hi.trans hi') hi'')
    (S.ξ_obj_eq i' i'' hi' hi'')
  simpa [ξObjIso, eqToIso] using S.ξ_map_eq i i' i'' hi hi' hi''

variable [IsCardinalAccessibleCategory K κ]

/-- An arbitrary cocone, available because the presentable costructured-arrow category is
`κ`-filtered and the partial index is `κ`-small. -/
@[irreducible]
noncomputable def c (S : ISeg κ φ ψ X Λ j) (hΛ : HasCardinalLT Λ κ) : Cocone S.ξ :=
  IsCardinalFiltered.cocone (κ := κ) S.ξ <| by
    rw [hasCardinalLT_arrow_iff_of_isThin]
    exacts [hΛ.of_injective _ Subtype.val_injective,
      Cardinal.IsRegular.aleph0_le Fact.out]

/-- Extend a compatible segment by the chosen cocone at a limit stage. -/
noncomputable def extendLimit [NoMaxOrder Λ] (S : ISeg κ φ ψ X Λ j)
    (hΛ : HasCardinalLT Λ κ) (hj : Order.IsSuccLimit j) : PartialChain κ φ ψ X Λ j where
  ξ := SmallObject.SuccStruct.ofCocone (c S hΛ)
  eq_succ i hi := by
    have hi' : Order.succ i < j := (Order.IsSuccLimit.succ_lt_iff hj).2 hi
    have h := (S.val (Order.succ i) hi').eq_succ i (Order.lt_succ i)
    have e := SmallObject.SuccStruct.arrowMap_ofCocone (c S hΛ) i (Order.succ i)
      (Order.le_succ i) hi'
    simp only [SmallObject.SuccStruct.arrowMap] at e
    rw [← (EqualizingStep κ φ ψ (X := X)).arrow_mk_mem_toSet_iff] at h ⊢
    rwa [e, S.arrow_map_eq i (Order.succ i) (Order.succ i) (Order.le_succ i) (by valid) hi']

lemma trunc_extendLimit [NoMaxOrder Λ] (S : ISeg κ φ ψ X Λ j)
    (hΛ : HasCardinalLT Λ κ) (hj : Order.IsSuccLimit j)
    (i : Λ) (hi : i < j) :
    (S.extendLimit hΛ hj).trunc κ hi.le = S.val i hi := by
  apply PartialChain.ext
  refine Functor.ext (fun ⟨k, hk⟩ ↦ ?_) (fun ⟨k, hk⟩ ⟨l, hl⟩ f ↦ ?_)
  · exact (SmallObject.SuccStruct.ofCocone_obj_eq (c S hΛ) k (lt_of_le_of_lt hk hi)).trans
      (S.ξ_obj_eq k i hk hi)
  · have e₁ := SmallObject.SuccStruct.arrowMap_ofCocone (c S hΛ) k l (leOfHom f)
      (lt_of_le_of_lt hl hi)
    simp only [SmallObject.SuccStruct.arrowMap] at e₁
    obtain ⟨hX, _hY, hm⟩ := (Arrow.mk_eq_mk_iff _ _).1
      (e₁.trans (S.arrow_map_eq k l i (leOfHom f) (by valid) hi))
    -- Expose only the two restriction functors; endpoint transports come from the arrow equality.
    change (SmallObject.SuccStruct.ofCocone (c S hΛ)).map (homOfLE (leOfHom f)) = _
    exact hm

end ISeg

/-- A global compatible system of partial chains. -/
@[implicit_reducible]
def Seg : Type _ := (PartialChain.functor κ (φ := φ) (ψ := ψ) (X := X) (Λ := Λ)).sections

namespace Seg

open Opposite

variable {κ φ ψ X Λ}

/-- The top object at one stage of a global chain. -/
abbrev ξ (S : Seg κ φ ψ X Λ) (i : Λ) : Over κ X :=
  (S.val (op i)).ξ.obj (iic% i i)

lemma ξ_obj_eq (S : Seg κ φ ψ X Λ) (i k : Λ) (hi : i ≤ k) :
    S.ξ i = (S.val (op k)).ξ.obj (iic% i k) :=
  congr($(S.property (homOfLE hi : i ⟶ k).op).ξ.obj (iic% i i)).symm

/-- Equality comparison between a stage and its representation in a later partial chain. -/
def ξObjIso (S : Seg κ φ ψ X Λ) (i k : Λ) (hi : i ≤ k) :
    S.ξ i ≅ (S.val (op k)).ξ.obj (iic% i k) :=
  eqToIso <| S.ξ_obj_eq i k hi

/-- The underlying chain of presentable costructured arrows. -/
@[implicit_reducible]
def functor (S : Seg κ φ ψ X Λ) : Λ ⥤ Over κ X where
  obj := S.ξ
  map {s t} f :=
    (S.ξObjIso s t (leOfHom f)).hom ≫
      (S.val (op t)).ξ.map (homOfLE (leOfHom f)) ≫
      (S.ξObjIso t t le_rfl).inv
  map_comp {u v w} f g := by
    have h := (S.val (op w)).ξ.map_comp
      (homOfLE (leOfHom f : ⟨u, by simpa using (leOfHom (f ≫ g))⟩ ≤
        ⟨v, by simpa using leOfHom g⟩))
      (homOfLE (leOfHom g : (⟨v, by simpa using leOfHom g⟩ : Set.Iic w) ≤
        iic% w w))
    simp only [homOfLE_comp] at h
    have h' : (S.val (op v)).ξ =
        ((PartialChain.functor κ).map (homOfLE _).op (S.val (op w))).ξ :=
      congr($(S.property (homOfLE (leOfHom g) : (iic% v w) ⟶ iic% w w).op).ξ).symm
    simp [ξObjIso, ξ, h, Functor.congr_hom h', trunc]

lemma arrow_map_eq (S : Seg κ φ ψ X Λ) (i i' : Λ) (hi : i ≤ i') :
    Arrow.mk (S.functor.map (homOfLE hi)) =
      Arrow.mk ((S.val (op i')).ξ.map (homOfLE hi : iic% i i' ⟶ iic% i' i')) := by
  apply Arrow.ext (S.ξ_obj_eq i i' hi) (S.ξ_obj_eq i' i' le_rfl)
  rfl

lemma arrow_succ_eq [NoMaxOrder Λ] (S : Seg κ φ ψ X Λ) (i : Λ) :
    Arrow.mk (S.functor.map (homOfLE (Order.le_succ i))) =
      Arrow.mk ((S.val (op (Order.succ i))).ξ.map
        (homOfLE (Order.le_succ i) : iic% i (Order.succ i) ⟶
          iic% (Order.succ i) (Order.succ i))) :=
  S.arrow_map_eq i (Order.succ i) (Order.le_succ i)

lemma eq_succ [NoMaxOrder Λ] (S : Seg κ φ ψ X Λ) (i : Λ) :
    EqualizingStep κ φ ψ (X := X) (S.functor.map (homOfLE (Order.le_succ i))) := by
  have h := (S.val (op (Order.succ i))).eq_succ i (Order.lt_succ i)
  rw [← (EqualizingStep κ φ ψ (X := X)).arrow_mk_mem_toSet_iff] at h ⊢
  rwa [S.arrow_succ_eq i]

lemma initial_obj_eq [OrderBot Λ] (S : Seg κ φ ψ X Λ) (T : Over κ X)
    (hS : S.val (op (⊥ : Λ)) = PartialChain.mkBot κ T) : S.functor.obj ⊥ = T := by
  change (S.val (op ⊥)).ξ.obj (iic% (⊥ : Λ) (⊥ : Λ)) = T
  rw [hS]
  rfl

/-- The initial stage is canonically identified with the chosen starting object. -/
def initialObjIso [OrderBot Λ] (S : Seg κ φ ψ X Λ) (T : Over κ X)
    (hS : S.val (op (⊥ : Λ)) = PartialChain.mkBot κ T) : T ≅ S.functor.obj ⊥ :=
  eqToIso (S.initial_obj_eq T hS).symm

end Seg

variable [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ]

/-- Generic transfinite induction data for the dense equalizing-chain construction. -/
noncomputable def inductionData [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (hX : equifier φ ψ X) :
    (PartialChain.functor κ (φ := φ) (ψ := ψ) (X := X) (Λ := Λ)).WellOrderInductionData :=
  .ofExists
    (fun i hi b ↦ by
      obtain ⟨T, a, ha⟩ := exists_equalizing_successor κ φ ψ X hX
        (b.ξ.obj ⟨i, le_rfl⟩)
      exact ⟨b.extendSucc κ hi T a ha, b.trunc_extendSucc κ hi T a ha⟩)
    (fun j hj S ↦
      let S' : ISeg κ φ ψ X Λ j := S
      ⟨S'.extendLimit hΛ hj, fun i hi ↦ S'.trunc_extendLimit hΛ hj i hi⟩)

/-- The named global equalizing chain with a prescribed initial stage. -/
noncomputable def equalizingChain [OrderBot Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (hX : equifier φ ψ X) (T : Over κ X) : Seg κ φ ψ X Λ :=
  (inductionData κ φ ψ X Λ hΛ hX).sectionsMk (PartialChain.mkBot κ T)

lemma equalizingChain_val_bot [OrderBot Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (hX : equifier φ ψ X) (T : Over κ X) :
    (equalizingChain κ φ ψ X Λ hΛ hX T).val (Opposite.op (⊥ : Λ)) =
      PartialChain.mkBot κ T :=
  (inductionData κ φ ψ X Λ hΛ hX).sectionsMk_val_op_bot _

end PartialChain

variable [IsCardinalAccessibleCategory K κ]

omit [IsCardinalAccessibleCategory K κ] in
/-- The global chain colimit is `κ`-presentable in the ambient category. -/
lemma colimit_presentable [HasColimitsOfShape Λ (Over κ X)]
    (S : PartialChain.Seg κ φ ψ X Λ) :
    IsCardinalPresentable (colimit S.functor).left.obj κ :=
  (colimit S.functor).left.property

omit [IsCardinalAccessibleCategory K κ] in
/-- Every global equalizing chain has its colimit in the equifier. -/
lemma mem_equifier_colimit [NoMaxOrder Λ] [HasColimitsOfShape Λ K]
    [HasColimitsOfShape Λ (isCardinalPresentable K κ).FullSubcategory]
    [HasColimitsOfShape Λ (Over κ X)]
    [PreservesColimitsOfShape Λ (isCardinalPresentable K κ).ι]
    [PreservesColimitsOfShape Λ F] (S : PartialChain.Seg κ φ ψ X Λ) :
    equifier φ ψ (colimit S.functor).left.obj := by
  apply mem_equifier φ ψ
  apply (isColimitOfPreserves
    (CostructuredArrow.proj (isCardinalPresentable K κ).ι X ⋙
      (isCardinalPresentable K κ).ι ⋙ F) (colimit.isColimit S.functor)).hom_ext
  intro j
  have h := (equalizingStep_iff κ φ ψ (X := X)
    (S.functor.map (homOfLE (Order.le_succ j)))).1
    (S.eq_succ j)
  have hw := congrArg (fun q ↦ q.left.hom)
    (colimit.w S.functor (homOfLE (Order.le_succ j) : j ⟶ Order.succ j))
  have hw' : (S.functor.map (homOfLE (Order.le_succ j))).left.hom ≫
      (colimit.ι S.functor (Order.succ j)).left.hom = (colimit.ι S.functor j).left.hom := by
    simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom] using hw
  change F.map (colimit.ι S.functor j).left.hom ≫ φ.app (colimit S.functor).left.obj =
    F.map (colimit.ι S.functor j).left.hom ≫ ψ.app (colimit S.functor).left.obj
  calc
    _ = φ.app (S.functor.obj j).left.obj ≫ G.map (colimit.ι S.functor j).left.hom := by
      simpa only [ObjectProperty.ι_obj, Functor.const_obj_obj] using
        φ.naturality (colimit.ι S.functor j).left.hom
    _ = (φ.app (S.functor.obj j).left.obj ≫
        G.map (S.functor.map (homOfLE (Order.le_succ j))).left.hom) ≫
        G.map (colimit.ι S.functor (Order.succ j)).left.hom := by
      simp only [Category.assoc, ← G.map_comp, hw']
    _ = (ψ.app (S.functor.obj j).left.obj ≫
        G.map (S.functor.map (homOfLE (Order.le_succ j))).left.hom) ≫
        G.map (colimit.ι S.functor (Order.succ j)).left.hom := by rw [h]
    _ = ψ.app (S.functor.obj j).left.obj ≫ G.map (colimit.ι S.functor j).left.hom := by
      simp only [Category.assoc, ← G.map_comp, hw']
    _ = F.map (colimit.ι S.functor j).left.hom ≫ ψ.app (colimit S.functor).left.obj := by
      simpa only [ObjectProperty.ι_obj, Functor.const_obj_obj] using
        (ψ.naturality (colimit.ι S.functor j).left.hom).symm

/-- Factor a presentable source through an initial stage of the dense presentation. -/
lemma exists_initial_over (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) :
    ∃ (T : Over κ X) (g : A ⟶ T.left.obj), g ≫ T.hom = f := by
  let hK := (isCardinalPresentable K κ).ι.denseAt X
  obtain ⟨T, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hK f
  dsimp at g hg
  simp only [Category.id_comp] at hg
  exact ⟨T, g, hg⟩

/-- A chosen initial presentable stage factoring a map from a presentable source. -/
noncomputable def initialOver (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) : Over κ X :=
  (exists_initial_over κ A X f).choose

/-- The chosen map from the source to its initial presentable stage. -/
noncomputable def initialMap (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) :
    A ⟶ (initialOver κ A X f).left.obj :=
  (exists_initial_over κ A X f).choose_spec.choose

/-- The initial stage factors the source map by construction. -/
lemma initialMap_comp (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) :
    initialMap κ A X f ≫ (initialOver κ A X f).hom = f :=
  (exists_initial_over κ A X f).choose_spec.choose_spec

/-- Named data for a factorization through an ambiently `κ`-presentable equifier object. -/
structure PresentableFactorization {A X : K} (f : A ⟶ X) where
  Y : K
  presentable : IsCardinalPresentable Y κ
  mem_equifier : equifier φ ψ Y
  g : A ⟶ Y
  h : Y ⟶ X
  factor : f = g ≫ h

/-- Positselski's equalizing-chain factorization, with arbitrary infinite `lam < κ`. -/
noncomputable def factorization (lam : Cardinal.{w}) (hlam₀ : Cardinal.aleph0 ≤ lam)
    (hlamκ : lam < κ) [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) (hX : equifier φ ψ X) :
    PresentableFactorization κ φ ψ f := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  letI : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  letI : OrderBot lam.ord.ToType := WellFoundedLT.toOrderBot _
  letI : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  letI : (isCardinalPresentable K κ).IsClosedUnderColimitsOfShape lam.ord.ToType :=
    have : Small.{w} lam.ord.ToType := hlam.small
    isClosedUnderColimitsOfShape_isCardinalPresentable K (by
      rwa [hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)])
  letI : HasColimitsOfShape lam.ord.ToType (Over κ X) := inferInstance
  let T := initialOver κ A X f
  let g₀ := initialMap κ A X f
  have hg₀ := initialMap_comp κ A X f
  let S := PartialChain.equalizingChain κ φ ψ X lam.ord.ToType hlam hX T
  let e := S.initialObjIso T (PartialChain.equalizingChain_val_bot κ φ ψ X lam.ord.ToType hlam hX T)
  let g : A ⟶ (colimit S.functor).left.obj :=
    g₀ ≫ e.hom.left.hom ≫ (colimit.ι S.functor ⊥).left.hom
  refine PresentableFactorization.mk (colimit S.functor).left.obj
    (colimit_presentable κ φ ψ X lam.ord.ToType S)
    (mem_equifier_colimit κ φ ψ X lam.ord.ToType S) g
    (colimit S.functor).hom ?_
  have he := ObjectProperty.CostructuredArrow.left_hom_comp_hom e.hom
  have hl := ObjectProperty.CostructuredArrow.left_hom_comp_hom (colimit.ι S.functor ⊥)
  dsimp [g]
  simp only [Category.assoc, hl, he]
  simpa [T, g₀] using hg₀.symm

section FactorizationAPI

variable (lam : Cardinal.{w}) (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
  [IsCardinalAccessibleCategory L κ] [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
  [F.PreservesCardinalPresentable κ] [HasColimitsOfShape lam.ord.ToType K]
  [HasColimitsOfShape lam.ord.ToType L] [PreservesColimitsOfShape lam.ord.ToType F]
  [PreservesColimitsOfShape lam.ord.ToType G] (A X : K) [IsCardinalPresentable A κ]
  (f : A ⟶ X) (hX : equifier φ ψ X)

/-- The named construction's middle object is `κ`-presentable in `K`. -/
lemma factorization_presentable :
    IsCardinalPresentable (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).Y κ :=
  (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).presentable

/-- The named construction's middle object lies in the equifier. -/
lemma factorization_mem_equifier :
    equifier φ ψ (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).Y :=
  (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).mem_equifier

/-- The named construction satisfies the exact requested factorization equation. -/
lemma factorization_factor :
    f = (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).g ≫
      (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).h :=
  (factorization κ φ ψ lam hlam₀ hlamκ A X f hX).factor

end FactorizationAPI

/-- The existential form of AccessibleLimits §1.2.3. -/
theorem exists_presentable_factorization (lam : Cardinal.{w}) (hlam₀ : Cardinal.aleph0 ≤ lam)
    (hlamκ : lam < κ) [IsCardinalAccessibleCategory L κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    (A X : K) [IsCardinalPresentable A κ] (f : A ⟶ X) (hX : equifier φ ψ X) :
    ∃ (Y : K), IsCardinalPresentable Y κ ∧ equifier φ ψ Y ∧
      ∃ (g : A ⟶ Y) (h : Y ⟶ X), f = g ≫ h :=
  let d := factorization κ φ ψ lam hlam₀ hlamκ A X f hX
  ⟨d.Y, d.presentable, d.mem_equifier, d.g, d.h, d.factor⟩

end EquifierPresentable

end CategoryTheory
