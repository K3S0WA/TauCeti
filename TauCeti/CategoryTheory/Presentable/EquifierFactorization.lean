/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Presentable.Equifier
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
public import Mathlib.CategoryTheory.SmallObject.Iteration.Basic

public import Mathlib.CategoryTheory.SmallObject.Iteration.ExtendToSucc
public import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone

/-!
# Presentable factorization through equifiers

A map from a presentable object to an equifier factors through a presentable object of the
same equifier. The construction uses the dense filtered presentation of the target and an
explicit transfinite chain whose successive maps equalize the two natural transformations.

## Main results

* `Equifier.equalizingChain`: the named `λ.ord.ToType` chain and its bottom identification.
* `Equifier.presentableFactorization`: the presentable equifier object, both maps and the exact
  factorization equation.
* `Equifier.exists_presentable_factorization`: the short existential corollary.

Only the source functor is required to preserve presentable objects. No accessibility theorem for
the equifier and no identification of its presentable objects is asserted here.
-/

@[expose] public section

universe w v v' u u' t

namespace CategoryTheory.Equifier

open CategoryTheory Limits Opposite

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]
variable {F G : K ⥤ L} (φ ψ : F ⟶ G) (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- The property of an arrow between presentable objects over `X` whose underlying map
successively equalizes `φ` and `ψ`. -/
def EqualizingArrow {X : K} (a : Arrow (CostructuredArrow (isCardinalPresentable K κ).ι X)) :
    Prop :=
  F.map a.hom.left.hom ≫ φ.app a.right.left.obj =
    F.map a.hom.left.hom ≫ ψ.app a.right.left.obj

/-- Introduction and elimination for `EqualizingArrow`. -/
lemma equalizingArrow_iff {X : K}
    (a : Arrow (CostructuredArrow (isCardinalPresentable K κ).ι X)) :
    EqualizingArrow φ ψ κ a ↔
      F.map a.hom.left.hom ≫ φ.app a.right.left.obj =
        F.map a.hom.left.hom ≫ ψ.app a.right.left.obj :=
  Iff.rfl

/-- Every presentable object over an equifier has an equalizing successor in its dense
presentable presentation. -/
lemma exists_equalizingArrow [IsCardinalAccessibleCategory K κ]
    [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    {X : K} (hX : equifier φ ψ X)
    (B : CostructuredArrow (isCardinalPresentable K κ).ι X) :
    ∃ (C : CostructuredArrow (isCardinalPresentable K κ).ι X) (u : B ⟶ C),
      EqualizingArrow φ ψ κ (Arrow.mk u) := by
  have := G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ
    (CostructuredArrow (isCardinalPresentable K κ).ι X)
  let hc := isColimitOfPreserves G ((isCardinalPresentable K κ).ι.denseAt X)
  have hφψ : φ.app B.left.obj ≫ G.map B.hom = ψ.app B.left.obj ≫ G.map B.hom := by
    calc
      _ = F.map B.hom ≫ φ.app X := by simp
      _ = F.map B.hom ≫ ψ.app X := by rw [eq_of_mem_equifier hX]
      _ = _ := by simp
  obtain ⟨C, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc
    (φ.app B.left.obj) (ψ.app B.left.obj) (by simpa using hφψ)
  refine ⟨C, u, (equalizingArrow_iff φ ψ κ _).2 ?_⟩
  calc
    _ = φ.app B.left.obj ≫ G.map u.left.hom := by simp
    _ = ψ.app B.left.obj ≫ G.map u.left.hom := hu
    _ = _ := by simp


/-- A partial chain over `X`, with equalizing equations at all successor stages. -/
@[ext]
structure PartialChain (Λ : Type t) [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
    (X : K) (i : Λ) where
  /-- The chain of presentable objects over `X`. -/
  ξ : Set.Iic i ⥤ CostructuredArrow (isCardinalPresentable K κ).ι X
  /-- Every incoming successor map equalizes `φ` and `ψ`. -/
  eq_succ (j : Λ) (hj : j < i) :
    EqualizingArrow φ ψ κ (SmallObject.SuccStruct.arrowSucc ξ j hj)

namespace PartialChain

variable {Λ : Type t} [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
variable {X : K} {i : Λ}

/-- Restrict a partial chain to an initial segment. -/
@[implicit_reducible]
def trunc {i i' : Λ} (hii' : i ≤ i') (d : PartialChain φ ψ κ Λ X i') :
    PartialChain φ ψ κ Λ X i where
  ξ := SmallObject.restrictionLE d.ξ hii'
  eq_succ j hj := d.eq_succ j (hj.trans_le hii')

/-- Partial chains form a presheaf over the opposite order. -/
abbrev functor (Λ : Type t) [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ] (X : K) :
    Λᵒᵖ ⥤ Type _ where
  obj i := PartialChain φ ψ κ Λ X i.unop
  map f := TypeCat.ofHom <| trunc φ ψ κ (leOfHom f.unop)

/-- Extend a partial chain by a specified equalizing successor. -/
noncomputable def extendToSucc (d : PartialChain φ ψ κ Λ X i)
    {C : CostructuredArrow (isCardinalPresentable K κ).ι X}
    (u : d.ξ.obj ⟨i, le_rfl⟩ ⟶ C) (hu : EqualizingArrow φ ψ κ (Arrow.mk u)) :
    PartialChain φ ψ κ Λ X (Order.succ i) where
  ξ := SmallObject.SuccStruct.extendToSucc (not_isMax i) d.ξ u
  eq_succ j hj := by
    obtain hji | rfl := ((Order.lt_succ_iff_of_not_isMax (not_isMax i)).mp hj).lt_or_eq
    · rw [SmallObject.SuccStruct.arrowSucc,
        SmallObject.SuccStruct.arrowMap_extendToSucc (not_isMax i) d.ξ u j
          (Order.succ j) (Order.le_succ j) (Order.succ_le_of_lt hji)]
      exact d.eq_succ j hji
    · simpa only [SmallObject.SuccStruct.arrowSucc_extendToSucc] using hu

/-- The extension really restricts to the original partial chain. -/
lemma trunc_extendToSucc (d : PartialChain φ ψ κ Λ X i)
    {C : CostructuredArrow (isCardinalPresentable K κ).ι X}
    (u : d.ξ.obj ⟨i, le_rfl⟩ ⟶ C) (hu : EqualizingArrow φ ψ κ (Arrow.mk u)) :
    trunc φ ψ κ (Order.le_succ i) (extendToSucc φ ψ κ d u hu) = d := by
  refine PartialChain.ext (Functor.ext (fun j ↦ ?_) (fun j k f ↦ ?_))
  · simpa [trunc, extendToSucc, SmallObject.restrictionLE] using!
      SmallObject.SuccStruct.extendToSucc_obj_eq (not_isMax i) d.ξ u j.val j.property
  · simp only [trunc, PartialChain.extendToSucc, SmallObject.restrictionLE_map]
    rw [SmallObject.SuccStruct.extendToSucc_map (not_isMax i) d.ξ u j.val k.val
      (leOfHom f) k.property]
    rfl

/-- Successor restriction is surjective: choose an equalizing successor of the top object. -/
theorem surjective_trunc_succ [IsCardinalAccessibleCategory K κ]
    [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    (hX : equifier φ ψ X) (i : Λ) :
    Function.Surjective (trunc φ ψ κ (Order.le_succ i) :
      PartialChain φ ψ κ Λ X (Order.succ i) → PartialChain φ ψ κ Λ X i) := by
  intro d
  obtain ⟨C, u, hu⟩ := exists_equalizingArrow φ ψ κ hX (d.ξ.obj ⟨i, le_rfl⟩)
  exact ⟨extendToSucc φ ψ κ d u hu, trunc_extendToSucc φ ψ κ d u hu⟩

end PartialChain

local macro "valid" : tactic =>
  `(tactic| grind (ematch := 3) (gen := 3)
    +order -ext -etaStruct -extAll -ring +lia -inj -ac -funCC -linarith -mbtc only
      [Subtype.mk_le_mk, Subtype.mk_lt_mk, Order.le_succ_iff_eq_or_le, Order.lt_succ_iff,
        Set.mem_Iic, Set.mem_Iio, Order.IsSuccLimit.succ_lt, → Order.succ_lt_succ, → bot_unique,
        not_lt_bot])

local macro "iio% " i:term:max j:term:max : term => `((⟨$i, by valid⟩ : Set.Iio $j))
local macro "iic% " i:term:max j:term:max : term => `((⟨$i, by valid⟩ : Set.Iic $j))

/-- A compatible family of partial chains below a limit index. -/
structure InitialSegment (Λ : Type t) [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
    (X : K) (j : Λ) : Type _ where
  /-- The raw compatible family of partial chains. -/
  val : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    PartialChain.functor φ ψ κ Λ X).sections

namespace InitialSegment

variable {Λ : Type t} [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
variable {X : K} {j : Λ}

/-- The component of an initial segment at `t < j`. -/
def component (S : InitialSegment φ ψ κ Λ X j) (t : Λ) (ht : t < j := by valid) :
    PartialChain φ ψ κ Λ X t :=
  S.val.val (op (iio% t j))


/-- Compatibility of the components of an initial segment. -/
lemma prop (S : InitialSegment φ ψ κ Λ X j) (t t' : Λ)
    (ht : t ≤ t' := by valid) (ht' : t' < j := by valid) :
    PartialChain.trunc φ ψ κ ht (InitialSegment.component φ ψ κ S t') =
      InitialSegment.component φ ψ κ S t :=
  S.val.property (homOfLE ht : (iio% t j) ⟶ (iio% t' j)).op

/-- The object indexed by `t` in the assembled chain. -/
abbrev ξ' (S : InitialSegment φ ψ κ Λ X j) (t : Set.Iio j) :
    CostructuredArrow (isCardinalPresentable K κ).ι X :=
  (InitialSegment.component φ ψ κ S t).ξ.obj (iic% t.val t.val)

/-- Comparison of the assembled object with a component chain. -/
abbrev ξ'ObjIso (S : InitialSegment φ ψ κ Λ X j) (i k : Λ)
    (hi : i ≤ k := by valid) (hk : k < j := by valid) :
    InitialSegment.ξ' φ ψ κ S (iio% i j) ≅ (InitialSegment.component φ ψ κ S k).ξ.obj (iic% i k) :=
  eqToIso <| congr($(InitialSegment.prop φ ψ κ S i k hi hk).ξ.obj _).symm

/-- Assemble the component chains into a single chain below `j`. -/
@[implicit_reducible]
def ξ (S : InitialSegment φ ψ κ Λ X j) :
    Set.Iio j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι X where
  obj t := InitialSegment.ξ' φ ψ κ S t
  map {s t} f :=
    (InitialSegment.ξ'ObjIso φ ψ κ S s.val t.val (leOfHom f) t.property).hom ≫
      (InitialSegment.component φ ψ κ S t).ξ.map (homOfLE (leOfHom f)) ≫
      (InitialSegment.ξ'ObjIso φ ψ κ S t.val t.val le_rfl t.property).inv
  map_comp {u v w} f g := by
    have h := (InitialSegment.component φ ψ κ S w).ξ.map_comp
      (homOfLE (leOfHom f :
        (⟨u.val, (leOfHom f).trans (leOfHom g)⟩ : Set.Iic w.val) ≤
          ⟨v.val, leOfHom g⟩))
      (homOfLE (leOfHom g :
        (⟨v.val, leOfHom g⟩ : Set.Iic w.val) ≤ ⟨w.val, le_rfl⟩))
    simp only [homOfLE_comp] at h
    simp [ξ'ObjIso, ξ', Set.Iio, h,
      Functor.congr_hom congr($(InitialSegment.prop φ ψ κ S v.val w.val (leOfHom g) w.prop).ξ).symm,
      PartialChain.trunc]

/-- The assembled chain agrees objectwise with every sufficiently large component. -/
lemma ξ_obj_eq (S : InitialSegment φ ψ κ Λ X j) (i k : Λ)
    (hi : i ≤ k := by valid) (hk : k < j := by valid) :
    (InitialSegment.ξ φ ψ κ S).obj (iio% i j) =
      (InitialSegment.component φ ψ κ S k).ξ.obj (iic% i k) :=
  congr($(S.val.property (homOfLE hi : iio% i j ⟶ iio% k j).op).ξ.obj (iic% i i)).symm

/-- Object comparison as an isomorphism. -/
def ξObjIso (S : InitialSegment φ ψ κ Λ X j) (i k : Λ)
    (hi : i ≤ k := by valid) (hk : k < j := by valid) :
    (InitialSegment.ξ φ ψ κ S).obj (iio% i j) ≅
      (InitialSegment.component φ ψ κ S k).ξ.obj (iic% i k) :=
  eqToIso <| InitialSegment.ξ_obj_eq φ ψ κ S i k hi hk

/-- The assembled chain agrees on morphisms with every sufficiently large component. -/
lemma ξ_map_eq (S : InitialSegment φ ψ κ Λ X j) (i i' i'' : Λ)
    (hi : i ≤ i' := by valid) (hi' : i' ≤ i'' := by valid) (hi'' : i'' < j := by valid) :
    (InitialSegment.ξ φ ψ κ S).map (homOfLE hi : iio% i j ⟶ iio% i' j) =
    (InitialSegment.ξObjIso φ ψ κ S i i'').hom ≫
      (InitialSegment.component φ ψ κ S i'').ξ.map (homOfLE hi : iic% i i'' ⟶ iic% i' i'') ≫
      (InitialSegment.ξObjIso φ ψ κ S i' i'').inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Eq.comm]
  have h := Functor.congr_hom
    congr($(InitialSegment.prop φ ψ κ S i' i'' hi' hi'').ξ).symm
      (homOfLE hi : iic% i i' ⟶ iic% i' i')
  simp [ξ, h, ξObjIso, eqToIso, PartialChain.trunc]

/-- Identify an arrow of the assembled chain with the corresponding arrow of a component. -/
lemma arrowMap_ξ (S : InitialSegment φ ψ κ Λ X j) (i k : Λ)
    (hi : i < k := by valid) (hk : k < j := by valid) :
    Arrow.mk ((InitialSegment.ξ φ ψ κ S).map
      (homOfLE hi.le : iio% i j ⟶ iio% k j)) =
      SmallObject.SuccStruct.arrowMap (InitialSegment.component φ ψ κ S k).ξ
        i k hi.le le_rfl := by
  apply Arrow.ext (InitialSegment.ξ_obj_eq φ ψ κ S i k hi.le hk)
    (InitialSegment.ξ_obj_eq φ ψ κ S k k le_rfl hk)
  exact InitialSegment.ξ_map_eq φ ψ κ S i k k hi.le le_rfl hk

/-- A filtered cocone over the assembled initial segment. -/
noncomputable def cocone [IsCardinalAccessibleCategory K κ]
    (S : InitialSegment φ ψ κ Λ X j) (hΛ : HasCardinalLT Λ κ) :
    Cocone (InitialSegment.ξ φ ψ κ S) :=
  IsCardinalFiltered.cocone (κ := κ) (InitialSegment.ξ φ ψ κ S) (by
    rw [hasCardinalLT_arrow_iff_of_isThin]
    exacts [hΛ.of_injective _ Subtype.val_injective,
      Cardinal.IsRegular.aleph0_le Fact.out])

/-- Extend an initial segment to `j` by a filtered cocone. -/
noncomputable def extend [IsCardinalAccessibleCategory K κ]
    (S : InitialSegment φ ψ κ Λ X j) (hΛ : HasCardinalLT Λ κ)
    (hj : Order.IsSuccLimit j) : PartialChain φ ψ κ Λ X j where
  ξ := SmallObject.SuccStruct.ofCocone (cocone φ ψ κ S hΛ)
  eq_succ k hk := by
    have hk' : Order.succ k < j := (Order.IsSuccLimit.succ_lt_iff hj).2 hk
    rw [SmallObject.SuccStruct.arrowSucc,
      SmallObject.SuccStruct.arrowMap_ofCocone (c := cocone φ ψ κ S hΛ)
        k (Order.succ k) (Order.le_succ k) hk',
      arrowMap_ξ φ ψ κ S k (Order.succ k) (Order.lt_succ_of_not_isMax (not_isMax k)) hk']
    exact (InitialSegment.component φ ψ κ S (Order.succ k) hk').eq_succ k
      (Order.lt_succ_of_not_isMax (not_isMax k))

/-- Restriction of the limit extension to any earlier component recovers that component. -/
lemma trunc_extend [IsCardinalAccessibleCategory K κ]
    (S : InitialSegment φ ψ κ Λ X j) (hΛ : HasCardinalLT Λ κ)
    (hj : Order.IsSuccLimit j) (i : Λ) (hi : i < j) :
    PartialChain.trunc φ ψ κ hi.le (extend φ ψ κ S hΛ hj) =
      InitialSegment.component φ ψ κ S i := by
  let h_obj (k : Set.Iic i) :
      (SmallObject.restrictionLE (extend φ ψ κ S hΛ hj).ξ hi.le).obj k =
        (InitialSegment.component φ ψ κ S i).ξ.obj k :=
    (SmallObject.SuccStruct.ofCocone_obj_eq (c := cocone φ ψ κ S hΛ)
      k.val (k.property.trans_lt hi)).trans
      (InitialSegment.ξ_obj_eq φ ψ κ S k.val i k.property hi)
  let e : SmallObject.restrictionLE (extend φ ψ κ S hΛ hj).ξ hi.le ≅
      (InitialSegment.component φ ψ κ S i).ξ :=
    NatIso.ofComponents (fun k ↦
      (SmallObject.SuccStruct.ofCoconeObjIso (cocone φ ψ κ S hΛ)
        k.val (k.property.trans_lt hi)) ≪≫
      (InitialSegment.ξObjIso φ ψ κ S k.val i k.property hi)) (by
      intro k l f
      dsimp [SmallObject.restrictionLE, extend]
      -- `restrictionLE_map` expresses the incoming map by `homOfLE (leOfHom f)`.
      change (SmallObject.SuccStruct.ofCocone (cocone φ ψ κ S hΛ)).map
        (homOfLE (leOfHom f)) ≫ _ ≫ _ = _
      rw [← Category.assoc, SmallObject.SuccStruct.ofCoconeObjIso_hom_naturality
          (c := cocone φ ψ κ S hΛ) k.val l.val (leOfHom f) (l.property.trans_lt hi),
        InitialSegment.ξ_map_eq φ ψ κ S k.val l.val i (leOfHom f) l.property hi]
      simp [Category.assoc, show homOfLE (leOfHom f) = f from Subsingleton.elim _ _])
  apply PartialChain.ext
  refine Functor.ext_of_iso e h_obj (fun k ↦ ?_)
  dsimp [e, SmallObject.restrictionLE, extend]
  change (SmallObject.SuccStruct.ofCoconeObjIso (cocone φ ψ κ S hΛ)
      k.val (k.property.trans_lt hi)).hom ≫
    (InitialSegment.ξObjIso φ ψ κ S k.val i k.property hi).hom = eqToHom (h_obj k)
  exact eqToHom_trans
    (SmallObject.SuccStruct.ofCocone_obj_eq (c := cocone φ ψ κ S hΛ)
      k.val (k.property.trans_lt hi))
    (InitialSegment.ξ_obj_eq φ ψ κ S k.val i k.property hi)

/-- The limit lifting required by `WellOrderInductionData`. -/
lemma exists_extension_limit [IsCardinalAccessibleCategory K κ]
    (S : InitialSegment φ ψ κ Λ X j) (hΛ : HasCardinalLT Λ κ)
    (hj : Order.IsSuccLimit j) :
    ∃ (y : PartialChain φ ψ κ Λ X j), ∀ (i : Λ) (hi : i < j),
      PartialChain.trunc φ ψ κ hi.le y = InitialSegment.component φ ψ κ S i :=
  ⟨extend φ ψ κ S hΛ hj, fun i hi ↦ trunc_extend φ ψ κ S hΛ hj i hi⟩

end InitialSegment

namespace PartialChain

variable {Λ : Type t} [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
variable {X : K}

/-- The transfinite recursion data for an equalizing chain over an equifier. -/
noncomputable def inductionData [IsCardinalAccessibleCategory K κ]
    [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
    (hX : equifier φ ψ X) (hΛ : HasCardinalLT Λ κ) :
    (functor φ ψ κ Λ X).WellOrderInductionData :=
  .ofExists
    (fun j _ ↦ surjective_trunc_succ φ ψ κ hX j)
    (fun _j hj S ↦ InitialSegment.exists_extension_limit φ ψ κ ⟨S⟩ hΛ hj)

/-- A partial chain at the bottom with a prescribed initial object. -/
noncomputable def mkBot [OrderBot Λ]
    (B : CostructuredArrow (isCardinalPresentable K κ).ι X) :
    PartialChain φ ψ κ Λ X ⊥ where
  ξ := (Functor.const _).obj B
  eq_succ _ hj := (by simp at hj)

/-- Extend the prescribed initial object by one equalizing successor. -/
noncomputable def mkSuccBot [OrderBot Λ]
    (B C : CostructuredArrow (isCardinalPresentable K κ).ι X)
    (u : B ⟶ C) (hu : EqualizingArrow φ ψ κ (Arrow.mk u)) :
    PartialChain φ ψ κ Λ X (Order.succ ⊥) :=
  extendToSucc φ ψ κ (mkBot φ ψ κ B) u hu

end PartialChain

/-- A global compatible family of partial equalizing chains. -/
structure ChainSections (Λ : Type t) [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
    (X : K) : Type _ where
  /-- The raw section of the partial-chain presheaf. -/
  val : (PartialChain.functor φ ψ κ Λ X).sections

namespace ChainSections

variable {Λ : Type t} [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
variable {X : K}

/-- The partial chain at one index. -/
def component (S : ChainSections φ ψ κ Λ X) (i : Λ) : PartialChain φ ψ κ Λ X i :=
  S.val.val (op i)

/-- Compatibility of the global components. -/
lemma prop (S : ChainSections φ ψ κ Λ X) {i k : Λ} (hi : i ≤ k) :
    PartialChain.trunc φ ψ κ hi (ChainSections.component φ ψ κ S k) =
      ChainSections.component φ ψ κ S i :=
  S.val.property (homOfLE hi : i ⟶ k).op

/-- The object at one index of the global chain. -/
abbrev ξ (S : ChainSections φ ψ κ Λ X) (i : Λ) :
    CostructuredArrow (isCardinalPresentable K κ).ι X :=
  (ChainSections.component φ ψ κ S i).ξ.obj ⟨i, le_rfl⟩

/-- Object comparison with a later component. -/
lemma ξ_obj_eq (S : ChainSections φ ψ κ Λ X) {i k : Λ} (hi : i ≤ k) :
    ChainSections.ξ φ ψ κ S i = (ChainSections.component φ ψ κ S k).ξ.obj ⟨i, hi⟩ :=
  congr($(ChainSections.prop φ ψ κ S hi).ξ.obj (iic% i i)).symm

/-- Object comparison as an isomorphism. -/
def ξObjIso (S : ChainSections φ ψ κ Λ X) {i k : Λ} (hi : i ≤ k) :
    ChainSections.ξ φ ψ κ S i ≅ (ChainSections.component φ ψ κ S k).ξ.obj ⟨i, hi⟩ :=
  eqToIso <| ChainSections.ξ_obj_eq φ ψ κ S hi

/-- The global equalizing chain. -/
@[implicit_reducible]
def functor (S : ChainSections φ ψ κ Λ X) :
    Λ ⥤ CostructuredArrow (isCardinalPresentable K κ).ι X where
  obj := ChainSections.ξ φ ψ κ S
  map {s t} f :=
    (ChainSections.ξObjIso φ ψ κ S (leOfHom f)).hom ≫
      (ChainSections.component φ ψ κ S t).ξ.map (homOfLE (leOfHom f)) ≫
      (ChainSections.ξObjIso φ ψ κ S (i := t) (k := t) le_rfl).inv
  map_comp {u v w} f g := by
    have h := (ChainSections.component φ ψ κ S w).ξ.map_comp
      (homOfLE (leOfHom f : (⟨u, (leOfHom f).trans (leOfHom g)⟩ : Set.Iic w) ≤
        ⟨v, leOfHom g⟩))
      (homOfLE (leOfHom g : (⟨v, leOfHom g⟩ : Set.Iic w) ≤ ⟨w, le_rfl⟩))
    simp only [homOfLE_comp] at h
    have hξ : (ChainSections.component φ ψ κ S v).ξ =
        ((PartialChain.functor φ ψ κ Λ X).map (homOfLE (leOfHom g)).op
          (ChainSections.component φ ψ κ S w)).ξ :=
      congr($(ChainSections.prop φ ψ κ S (leOfHom g)).ξ).symm
    simp [ξObjIso, ξ, h, Functor.congr_hom hξ, PartialChain.trunc]

/-- Morphism comparison with a later component. -/
lemma functor_map_eq (S : ChainSections φ ψ κ Λ X) {i k l : Λ}
    (hi : i ≤ k) (hkl : k ≤ l) :
    (ChainSections.functor φ ψ κ S).map (homOfLE hi : i ⟶ k) =
      (ChainSections.ξObjIso φ ψ κ S (hi.trans hkl)).hom ≫
        (ChainSections.component φ ψ κ S l).ξ.map (homOfLE hi : iic% i l ⟶ iic% k l) ≫
        (ChainSections.ξObjIso φ ψ κ S (i := k) (k := l) hkl).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Eq.comm]
  have h := Functor.congr_hom congr($(ChainSections.prop φ ψ κ S hkl).ξ).symm
    (homOfLE hi : iic% i k ⟶ iic% k k)
  simp [functor, h, ξObjIso, eqToIso, PartialChain.trunc]

/-- Identify a global-chain arrow with the corresponding arrow of a component. -/
lemma arrowMap_functor (S : ChainSections φ ψ κ Λ X) {i k : Λ} (hi : i < k) :
    Arrow.mk ((ChainSections.functor φ ψ κ S).map (homOfLE hi.le)) =
      SmallObject.SuccStruct.arrowMap (ChainSections.component φ ψ κ S k).ξ i k hi.le le_rfl := by
  apply Arrow.ext (ChainSections.ξ_obj_eq φ ψ κ S hi.le)
    (ChainSections.ξ_obj_eq φ ψ κ S (i := k) (k := k) le_rfl)
  exact ChainSections.functor_map_eq φ ψ κ S hi.le le_rfl

/-- Every successor map of the global chain equalizes `φ` and `ψ`. -/
lemma eq_succ (S : ChainSections φ ψ κ Λ X) (i : Λ) (hi : ¬ IsMax i) :
    EqualizingArrow φ ψ κ (Arrow.mk ((ChainSections.functor φ ψ κ S).map
      (homOfLE (Order.le_succ i)))) := by
  rw [ChainSections.arrowMap_functor φ ψ κ S (Order.lt_succ_of_not_isMax hi)]
  exact (ChainSections.component φ ψ κ S (Order.succ i)).eq_succ i (Order.lt_succ_of_not_isMax hi)

/-- The underlying diagram in `K` of a global equalizing chain. -/
abbrev UnderlyingChain (S : ChainSections φ ψ κ Λ X) : Λ ⥤ K :=
  ChainSections.functor φ ψ κ S ⋙ CostructuredArrow.proj (isCardinalPresentable K κ).ι X ⋙
    (isCardinalPresentable K κ).ι

@[simp]
lemma underlyingChain_obj (S : ChainSections φ ψ κ Λ X) (j : Λ) :
    (UnderlyingChain φ ψ κ S).obj j = ((ChainSections.functor φ ψ κ S).obj j).left.obj := rfl

@[simp]
lemma underlyingChain_map (S : ChainSections φ ψ κ Λ X) {i j : Λ} (f : i ⟶ j) :
    (UnderlyingChain φ ψ κ S).map f = ((ChainSections.functor φ ψ κ S).map f).left.hom := rfl

/-- The canonical cocone over the underlying chain, with point `X`. -/
@[implicit_reducible]
def coconeToTarget (S : ChainSections φ ψ κ Λ X) : Cocone (UnderlyingChain φ ψ κ S) where
  pt := X
  ι :=
    { app j := ((ChainSections.functor φ ψ κ S).obj j).hom
      naturality i j f := by
        simp }

/-- The colimit of a `κ`-small global chain is `κ`-presentable. -/
lemma isCardinalPresentable_colimit [LocallySmall.{w} K]
    [HasLimitsOfShape Λᵒᵖ (Type w)] [HasColimitsOfShape Λ K]
    (hΛ : HasCardinalLT Λ κ) (S : ChainSections φ ψ κ Λ X) :
    IsCardinalPresentable (colimit (UnderlyingChain φ ψ κ S)) κ := by
  have (j : Λ) : IsCardinalPresentable ((UnderlyingChain φ ψ κ S).obj j) κ :=
    ((ChainSections.functor φ ψ κ S).obj j).left.property
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ κ
      (Cardinal.IsRegular.aleph0_le Fact.out)).2 hΛ)

/-- The colimit of a global equalizing chain lies in the equifier. -/
lemma mem_equifier_colimit [HasColimitsOfShape Λ K]
    [PreservesColimitsOfShape Λ F] (S : ChainSections φ ψ κ Λ X) :
    equifier φ ψ (colimit (UnderlyingChain φ ψ κ S)) := by
  apply mem_equifier φ ψ
  apply (isColimitOfPreserves F (colimit.isColimit (UnderlyingChain φ ψ κ S))).hom_ext
  intro j
  have hs : F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
      φ.app ((UnderlyingChain φ ψ κ S).obj (Order.succ j)) =
      F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
      ψ.app ((UnderlyingChain φ ψ κ S).obj (Order.succ j)) :=
    ChainSections.eq_succ φ ψ κ S j (not_isMax j)
  change F.map (colimit.ι (UnderlyingChain φ ψ κ S) j) ≫ φ.app _ =
    F.map (colimit.ι (UnderlyingChain φ ψ κ S) j) ≫ ψ.app _
  calc
    _ = F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
        F.map (colimit.ι (UnderlyingChain φ ψ κ S) (Order.succ j)) ≫ φ.app _ := by
      rw [← colimit.w (UnderlyingChain φ ψ κ S) (homOfLE (Order.le_succ j)),
        Functor.map_comp, Category.assoc]
    _ = F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
        φ.app ((UnderlyingChain φ ψ κ S).obj (Order.succ j)) ≫
        G.map (colimit.ι (UnderlyingChain φ ψ κ S) (Order.succ j)) := by
      rw [φ.naturality]
    _ = F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
        ψ.app ((UnderlyingChain φ ψ κ S).obj (Order.succ j)) ≫
        G.map (colimit.ι (UnderlyingChain φ ψ κ S) (Order.succ j)) := by
      rw [← Category.assoc, hs, Category.assoc]
    _ = F.map ((UnderlyingChain φ ψ κ S).map (homOfLE (Order.le_succ j))) ≫
        F.map (colimit.ι (UnderlyingChain φ ψ κ S) (Order.succ j)) ≫ ψ.app _ := by
      rw [ψ.naturality]
    _ = _ := by
      rw [← colimit.w (UnderlyingChain φ ψ κ S) (homOfLE (Order.le_succ j)),
        Functor.map_comp, Category.assoc]

end ChainSections

/-- A `κ`-presentable object equipped with a map to `X`, viewed in its dense presentation. -/
def presentableArrow {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) :
    CostructuredArrow (isCardinalPresentable K κ).ι X :=
  CostructuredArrow.mk (Y := ⟨A, inferInstance⟩) (by exact f)

@[simp]
lemma presentableArrow_left_obj {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) :
    (presentableArrow κ f).left.obj = A := rfl

@[simp]
lemma presentableArrow_hom {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) :
    (presentableArrow κ f).hom = f := rfl

/-- A global equalizing chain beginning at a prescribed presentable arrow. -/
structure EqualizingChain (Λ : Type t) [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
    [OrderBot Λ] {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) where
  /-- The global chain. -/
  sections : ChainSections φ ψ κ Λ X
  /-- Its bottom object is the prescribed presentable arrow. -/
  bottom_eq : sections.functor.obj ⊥ = presentableArrow κ f

namespace EqualizingChain

variable {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X)

/-- The bottom identification transported from a prescribed first successor. -/
lemma bottom_eq_of_component {Λ : Type t} [LinearOrder Λ] [SuccOrder Λ] [NoMaxOrder Λ]
    [OrderBot Λ] (S : ChainSections φ ψ κ Λ X)
    (C : CostructuredArrow (isCardinalPresentable K κ).ι X)
    (u : presentableArrow κ f ⟶ C) (hu : EqualizingArrow φ ψ κ (Arrow.mk u))
    (hS : ChainSections.component φ ψ κ S (Order.succ ⊥) =
      PartialChain.mkSuccBot φ ψ κ (presentableArrow κ f) C u hu) :
    (ChainSections.functor φ ψ κ S).obj ⊥ = presentableArrow κ f := by
  calc
    (ChainSections.functor φ ψ κ S).obj ⊥ =
      (ChainSections.component φ ψ κ S (Order.succ ⊥)).ξ.obj
        (⟨⊥, bot_le⟩ : Set.Iic (Order.succ (⊥ : Λ))) :=
      ChainSections.ξ_obj_eq φ ψ κ S bot_le
    _ = (PartialChain.mkSuccBot φ ψ κ (presentableArrow κ f) C u hu).ξ.obj
        (⟨⊥, bot_le⟩ : Set.Iic (Order.succ (⊥ : Λ))) := by rw [hS]
    _ = (PartialChain.mkBot φ ψ κ (presentableArrow κ f)).ξ.obj
        (⟨⊥, bot_le⟩ : Set.Iic (⊥ : Λ)) := by
      simpa only [PartialChain.mkSuccBot, PartialChain.extendToSucc] using
        SmallObject.SuccStruct.extendToSucc_obj_eq (not_isMax (⊥ : Λ))
          (PartialChain.mkBot φ ψ κ (presentableArrow κ f)).ξ u ⊥ bot_le
    _ = presentableArrow κ f := rfl

end EqualizingChain

/-- Construct the transfinite equalizing chain for a map into an equifier. -/
noncomputable def equalizingChain (lam : Cardinal.{w}) (_hl : Cardinal.aleph0 ≤ lam)
    (hlκ : lam < κ) [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    [F.PreservesCardinalPresentable κ] [Nonempty lam.ord.ToType]
    [OrderBot lam.ord.ToType] [NoMaxOrder lam.ord.ToType]
    {A X : K} [IsCardinalPresentable A κ]
    (f : A ⟶ X) (hX : equifier φ ψ X) : EqualizingChain φ ψ κ lam.ord.ToType f := by
  have hΛ : HasCardinalLT lam.ord.ToType κ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] using hlκ
  let B := presentableArrow κ f
  let C := (exists_equalizingArrow φ ψ κ hX B).choose
  let u := (exists_equalizingArrow φ ψ κ hX B).choose_spec.choose
  have hu := (exists_equalizingArrow φ ψ κ hX B).choose_spec.choose_spec
  let D₀ : PartialChain φ ψ κ lam.ord.ToType X (Order.succ ⊥) :=
    PartialChain.mkSuccBot φ ψ κ B C u hu
  let data := PartialChain.inductionData φ ψ κ hX hΛ
  let S : ChainSections φ ψ κ lam.ord.ToType X :=
    ⟨(data.surjective' (Order.succ ⊥) (Order.not_isSuccLimit_succ ⊥) D₀).choose⟩
  have hS : ChainSections.component φ ψ κ S (Order.succ ⊥) = D₀ :=
    (data.surjective' (Order.succ ⊥) (Order.not_isSuccLimit_succ ⊥) D₀).choose_spec
  exact ⟨S, EqualizingChain.bottom_eq_of_component φ ψ κ f S C u hu hS⟩

/-- Named factorization data through a presentable object of an equifier. -/
structure PresentableFactorization {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) where
  /-- The presentable equifier object through which `f` factors. -/
  Y : K
  /-- `Y` is `κ`-presentable in `K`. -/
  isPresentable : IsCardinalPresentable Y κ
  /-- `Y` belongs to the equifier. -/
  mem_equifier : equifier φ ψ Y
  /-- The first factor of `f`. -/
  g : A ⟶ Y
  /-- The second factor of `f`. -/
  h : Y ⟶ X
  /-- The exact factorization equation. -/
  factorization : f = g ≫ h

/-- Positselski's presentable factorization through an equifier, as explicit data. -/
noncomputable def presentableFactorization (lam : Cardinal.{w}) (hl : Cardinal.aleph0 ≤ lam)
    (hlκ : lam < κ) [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    [F.PreservesCardinalPresentable κ] {A X : K} [IsCardinalPresentable A κ]
    (f : A ⟶ X) (hX : equifier φ ψ X) : PresentableFactorization φ ψ κ f := by
  have _ : Nonempty lam.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hl).ne'
  let _ := WellFoundedLT.toOrderBot lam.ord.ToType
  have _ : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hl
  let c := equalizingChain φ ψ κ lam hl hlκ f hX
  let S := c.sections
  let D := ChainSections.UnderlyingChain φ ψ κ S
  let e₀ : (ChainSections.functor φ ψ κ S).obj ⊥ = presentableArrow κ f := c.bottom_eq
  let Y := colimit D
  let e₀' : A = D.obj ⊥ := by
    change A = ((ChainSections.functor φ ψ κ S).obj ⊥).left.obj
    exact (presentableArrow_left_obj κ f).symm.trans (congrArg (fun Z ↦ Z.left.obj) e₀.symm)
  let g : A ⟶ Y := eqToHom e₀' ≫ colimit.ι D ⊥
  let h : Y ⟶ X := colimit.desc D (ChainSections.coconeToTarget φ ψ κ S)
  have hΛ : HasCardinalLT lam.ord.ToType κ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] using hlκ
  refine ⟨Y, ChainSections.isCardinalPresentable_colimit φ ψ κ hΛ S,
    ChainSections.mem_equifier_colimit φ ψ κ S, g, h, ?_⟩
  dsimp [g, h]
  rw [Category.assoc, colimit.ι_desc]
  change f = eqToHom e₀' ≫ ((ChainSections.functor φ ψ κ S).obj ⊥).hom
  have hw := ObjectProperty.CostructuredArrow.left_hom_comp_hom
    (eqToHom e₀.symm : presentableArrow κ f ⟶ (ChainSections.functor φ ψ κ S).obj ⊥)
  simpa only [presentableArrow_hom, CostructuredArrow.eqToHom_left,
    ChainSections.underlyingChain_obj, presentableArrow_left_obj,
    ObjectProperty.eqToHom_hom] using hw.symm

/-- Every map from a `κ`-presentable object to an equifier factors through a
`κ`-presentable object of the same equifier. -/
theorem exists_presentable_factorization (lam : Cardinal.{w}) (hl : Cardinal.aleph0 ≤ lam)
    (hlκ : lam < κ) [IsCardinalAccessibleCategory K κ] [IsCardinalAccessibleCategory L κ]
    [HasColimitsOfShape lam.ord.ToType K] [HasColimitsOfShape lam.ord.ToType L]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [PreservesColimitsOfShape lam.ord.ToType F] [PreservesColimitsOfShape lam.ord.ToType G]
    [F.PreservesCardinalPresentable κ] {A X : K} [IsCardinalPresentable A κ]
    (f : A ⟶ X) (hX : equifier φ ψ X) :
    ∃ (Y : K), IsCardinalPresentable Y κ ∧ equifier φ ψ Y ∧
      ∃ (g : A ⟶ Y) (h : Y ⟶ X), f = g ≫ h := by
  let d := presentableFactorization φ ψ κ lam hl hlκ f hX
  exact ⟨d.Y, d.isPresentable, d.mem_equifier, d.g, d.h, d.factorization⟩

end CategoryTheory.Equifier
