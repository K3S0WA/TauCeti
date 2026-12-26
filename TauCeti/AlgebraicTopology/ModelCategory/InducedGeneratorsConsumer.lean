/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer
public import TauCeti.AlgebraicTopology.ModelCategory.InducedGenerators
public import TauCeti.CategoryTheory.Codiscrete
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Limits.Unit
public import Mathlib.CategoryTheory.Limits.Connected

/-!
# Consumers and a smallness check for right-induced generators

The first example applies the exact strict-image acyclicity criterion to the empty-generator
model structure on `Type w`, with the identity adjunction, and retains its cofibrant-generation
conclusion and inverse-image class equalities.

The second example explains why strict images are necessary. On `Codiscrete (Type w)`, one identity
arrow is a small generator for a combinatorial model structure. Its essential image under the
identity functor contains every identity arrow. Literal `MorphismProperty.IsSmall.{w}` of that image
would make `Type w` small, contradicting `not_small_type`. Its strict image is nevertheless small by
`isSmall_strictMap`, and the combinatorial recognition theorem applies in the usual universe `w`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe w u

namespace HomotopicalAlgebra.InducedGeneratorsConsumer

open AccessibleModelConsumer

/-- All maps are weak equivalences in the explicit source model structure. -/
local instance consumerWeak : CategoryWithWeakEquivalences (Type w) where
  weakEquivalences := ⊤

/-- Isomorphisms are the cofibrations in the explicit source model structure. -/
local instance consumerCof : CategoryWithCofibrations (Type w) where
  cofibrations := isomorphisms (Type w)

/-- All maps are fibrations in the explicit source model structure. -/
local instance consumerFib : CategoryWithFibrations (Type w) where
  fibrations := ⊤

/-- Every map is a trivial fibration in the explicit source model structure. -/
lemma consumerTrivialFibrations : trivialFibrations (Type w) = ⊤ := by
  ext X Y f
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨trivial, trivial⟩

/-- Trivial cofibrations are exactly the isomorphisms in the explicit source model structure. -/
lemma consumerTrivialCofibrations : trivialCofibrations (Type w) = isomorphisms (Type w) := by
  ext X Y f
  constructor
  · intro hf
    exact hf.1
  · intro hf
    exact ⟨hf, trivial⟩

/-- The cofibration/trivial-fibration system is `(isomorphisms, ⊤)`. -/
local instance consumerCofWfs :
    IsWeakFactorizationSystem (cofibrations (Type w)) (trivialFibrations (Type w)) := by
  rw [show cofibrations (Type w) = isomorphisms (Type w) from rfl,
    consumerTrivialFibrations]
  exact isWeakFactorizationSystem_isomorphisms_top

/-- The trivial-cofibration/fibration system is `(isomorphisms, ⊤)`. -/
local instance consumerTrivialCofWfs :
    IsWeakFactorizationSystem (trivialCofibrations (Type w)) (fibrations (Type w)) := by
  rw [consumerTrivialCofibrations, show fibrations (Type w) = ⊤ from rfl]
  exact isWeakFactorizationSystem_isomorphisms_top

/-- The explicit model structure used by the ordinary-import application. -/
@[instance_reducible]
def consumerModel : ModelCategory (Type w) :=
  { @ModelCategory.mk' (Type w) _ consumerFib consumerCof consumerWeak _ _
      (inferInstance : (⊤ : MorphismProperty (Type w)).HasTwoOutOfThreeProperty)
      consumerCofWfs consumerTrivialCofWfs with
    categoryWithFibrations := consumerFib
    categoryWithCofibrations := consumerCof
    categoryWithWeakEquivalences := consumerWeak }

/-- Install the explicit source model structure locally. -/
local instance consumerModelInstance : ModelCategory (Type w) := consumerModel

/-- The empty source class is small at the required universe. -/
local instance emptySmall : IsSmall.{w} (⊥ : MorphismProperty (Type w)) :=
  AccessibleModelConsumer.empty_isSmall

/-- The strict image of the empty class along the identity is empty. -/
lemma emptyStrictMap_id :
    (⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w)) = ⊥ :=
  strictMap_bot _

/-- The strict image of the empty class is small by the general strict-image instance. -/
local instance emptyStrictMapSmall :
    IsSmall.{w} ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w))) :=
  isSmall_strictMap _ _

/-- The strict image of the empty class admits the small object argument. -/
local instance emptyStrictMapSOA :
    HasSmallObjectArgument.{w} ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w))) := by
  rw [emptyStrictMap_id]
  exact AccessibleModelConsumer.empty_hasSmallObjectArgument

/-- The empty classes cofibrantly generate the explicit source model structure. -/
lemma empty_cofibrantlyGenerated : IsCofibrantlyGenerated.{w} (Type w) ⊥ ⊥ where
  hasSmallObjectArgument_I := AccessibleModelConsumer.empty_hasSmallObjectArgument
  hasSmallObjectArgument_J := AccessibleModelConsumer.empty_hasSmallObjectArgument
  cofibrations_eq := AccessibleModelConsumer.empty_rlp_llp.symm
  trivialCofibrations_eq := consumerTrivialCofibrations.trans
    AccessibleModelConsumer.empty_rlp_llp.symm

/-- The exact strict-image criterion constructs a cofibrantly generated right-induced structure for
the identity adjunction, with the actual inverse-image weak-equivalence, fibration and cofibration
classes. -/
theorem type_rightInduced_cofibrantlyGenerated :
    ∃ (MC : ModelCategory (Type w))
        (hI : ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w))).IsSmall.{w})
        (hJ : ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w))).IsSmall.{w}),
      @IsCofibrantlyGenerated.{w} (Type w) _ MC
        ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w)))
        ((⊥ : MorphismProperty (Type w)).strictMap (𝟭 (Type w))) hI hJ ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
          (@weakEquivalences _ _ consumerModel.categoryWithWeakEquivalences).inverseImage
            (𝟭 (Type w)) ∧
        @fibrations _ _ MC.categoryWithFibrations =
          (@fibrations _ _ consumerModel.categoryWithFibrations).inverseImage (𝟭 (Type w)) ∧
        @cofibrations _ _ MC.categoryWithCofibrations =
          ((@trivialFibrations _ _ consumerModel.categoryWithFibrations
            consumerModel.categoryWithWeakEquivalences).inverseImage (𝟭 (Type w))).llp ∧
        @trivialCofibrations _ _ MC.categoryWithCofibrations MC.categoryWithWeakEquivalences =
          ((@fibrations _ _ consumerModel.categoryWithFibrations).inverseImage
            (𝟭 (Type w))).llp ∧
        @trivialFibrations _ _ MC.categoryWithFibrations MC.categoryWithWeakEquivalences =
          (@trivialFibrations _ _ consumerModel.categoryWithFibrations
            consumerModel.categoryWithWeakEquivalences).inverseImage (𝟭 (Type w)) :=
  (exists_rightInduced_cofibrantlyGenerated_iff_strictMap
    (M := Type w) (C := Type w) (I := ⊥) (J := ⊥)
    empty_cofibrantlyGenerated Adjunction.id).2 (by
      intro X Y f _hf
      change (⊤ : MorphismProperty (Type w)) f
      trivial)

namespace CodiscreteCounterexample

variable (A : Type u) [Nonempty A]

/-- A nonempty codiscrete category is equivalent to the terminal category. -/
noncomputable def equivPUnit : Codiscrete A ≌ Discrete PUnit.{w + 1} :=
  ((CategoryTheory.equiv_punit_iff_unique (Codiscrete A)).2
    ⟨⟨Codiscrete.mk (Classical.arbitrary A)⟩,
      fun x y ↦ ⟨Codiscrete.uniqueHom x y⟩⟩).some

/-- A codiscrete category is essentially small at every universe. -/
noncomputable instance essentiallySmall : EssentiallySmall.{w} (Codiscrete A) := by
  let e := equivPUnit.{w} A
  exact (essentiallySmall_congr e).2 inferInstance

/-- A nonempty codiscrete category has all limits of the chosen size. -/
noncomputable instance hasLimitsOfSize : HasLimitsOfSize.{w, w} (Codiscrete A) :=
  Adjunction.has_limits_of_equivalence (equivPUnit.{w} A).functor

/-- A nonempty codiscrete category has all colimits of the chosen size. -/
noncomputable instance hasColimitsOfSize : HasColimitsOfSize.{w, w} (Codiscrete A) :=
  Adjunction.has_colimits_of_equivalence (equivPUnit.{w} A).functor

omit [Nonempty A] in
/-- Every object of a codiscrete category is presentable: all required factorizations and
equalities are automatic because every hom-type is a singleton. -/
lemma presentable (X : Codiscrete A) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalPresentable X κ := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c _hc
  have := isFiltered_of_isCardinalFiltered J κ
  obtain ⟨j⟩ : Nonempty J := IsFiltered.nonempty
  constructor
  · intro g
    exact ⟨j, default, Subsingleton.elim _ _⟩
  · intro j' f₁ f₂ _
    exact ⟨j', 𝟙 _, Subsingleton.elim _ _⟩

/-- A nonempty codiscrete category is locally presentable. The singleton generating property is
exhibited by the top object property, which is essentially small by terminality. -/
noncomputable instance locallyPresentable : IsLocallyPresentable.{w} (Codiscrete A) := by
  let κ := Cardinal.aleph0.{w}
  let _ : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : ObjectProperty.EssentiallySmall.{w} (⊤ : ObjectProperty (Codiscrete A)) :=
    (essentiallySmall_iff_objectPropertyEssentiallySmall_top _).1 inferInstance
  refine ⟨κ, inferInstance, ?_⟩
  refine { exists_generator := ⟨⊤, inferInstance, ?_⟩ }
  have hP : (⊤ : ObjectProperty (Codiscrete A)) ≤ isCardinalPresentable (Codiscrete A) κ :=
    fun X _ ↦ presentable A X κ
  refine { le_isCardinalPresentable := hP, exists_colimitsOfShape := ?_ }
  intro X
  refine ⟨Discrete PUnit.{w + 1}, inferInstance, inferInstance, ?_⟩
  exact ⟨{
    diag := (Functor.const _).obj X
    ι := 𝟙 _
    isColimit := isColimitConstCocone _ _
    prop_diag_obj := fun _ ↦ trivial }⟩

/-- The large codiscrete category used for the essential-image smallness counterexample. -/
abbrev Obj := Codiscrete (Type w)

/-- The fixed object underlying the singleton identity generator. -/
def point : Obj.{w} := Codiscrete.mk PUnit.{w + 1}

/-- The singleton class containing only the identity at `point`. -/
def generator : MorphismProperty Obj.{w} :=
  ofHoms (fun _ : PUnit.{w + 1} ↦ 𝟙 point)

/-- All maps are weak equivalences in the counterexample model structure. -/
local instance weak : CategoryWithWeakEquivalences Obj.{w} where
  weakEquivalences := ⊤

/-- Isomorphisms are the cofibrations in the counterexample model structure. -/
local instance cof : CategoryWithCofibrations Obj.{w} where
  cofibrations := isomorphisms Obj.{w}

/-- All maps are fibrations in the counterexample model structure. -/
local instance fib : CategoryWithFibrations Obj.{w} where
  fibrations := ⊤

/-- Every map is a trivial fibration. -/
lemma trivialFibrations_eq : trivialFibrations Obj.{w} = ⊤ := by
  ext X Y f
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨trivial, trivial⟩

/-- Trivial cofibrations are exactly the isomorphisms. -/
lemma trivialCofibrations_eq : trivialCofibrations Obj.{w} = isomorphisms Obj.{w} := by
  ext X Y f
  constructor
  · intro hf
    exact hf.1
  · intro hf
    exact ⟨hf, trivial⟩

/-- Finite limits are selected at the same universe as the combinatorial witness. -/
local instance finiteLimits : HasFiniteLimits Obj.{w} :=
  hasFiniteLimits_of_hasLimitsOfSize.{w, w} Obj.{w}

/-- Finite colimits are selected at the same universe as the combinatorial witness. -/
local instance finiteColimits : HasFiniteColimits Obj.{w} :=
  hasFiniteColimits_of_hasColimitsOfSize.{w, w} Obj.{w}

/-- The cofibration/trivial-fibration system is `(isomorphisms, ⊤)`. -/
local instance cofWfs :
    IsWeakFactorizationSystem (cofibrations Obj.{w}) (trivialFibrations Obj.{w}) := by
  rw [show cofibrations Obj.{w} = isomorphisms Obj.{w} from rfl, trivialFibrations_eq]
  exact isWeakFactorizationSystem_isomorphisms_top

/-- The trivial-cofibration/fibration system is also `(isomorphisms, ⊤)`. -/
local instance trivialCofWfs :
    IsWeakFactorizationSystem (trivialCofibrations Obj.{w}) (fibrations Obj.{w}) := by
  rw [trivialCofibrations_eq, show fibrations Obj.{w} = ⊤ from rfl]
  exact isWeakFactorizationSystem_isomorphisms_top

/-- The model structure with isomorphisms as cofibrations and all maps as fibrations and weak
equivalences. -/
@[instance_reducible]
def model : ModelCategory Obj.{w} :=
  { @ModelCategory.mk' Obj.{w} _ fib cof weak _ _
      (inferInstance : (⊤ : MorphismProperty Obj.{w}).HasTwoOutOfThreeProperty)
      cofWfs trivialCofWfs with
    categoryWithFibrations := fib
    categoryWithCofibrations := cof
    categoryWithWeakEquivalences := weak }

/-- Install the counterexample model structure locally. -/
local instance modelInstance : ModelCategory Obj.{w} := model

/-- Every map has the right lifting property against the singleton identity generator. -/
lemma generator_rlp : generator.{w}.rlp = ⊤ := by
  ext X Y f
  constructor
  · intro _
    trivial
  · intro _ A B i _hi
    exact HasLiftingProperty.of_left_iso i f

/-- The left lifting class of all maps is the class of isomorphisms. -/
lemma top_llp : (⊤ : MorphismProperty Obj.{w}).llp = isomorphisms Obj.{w} := by
  let _ : IsWeakFactorizationSystem (isomorphisms Obj.{w}) ⊤ :=
    isWeakFactorizationSystem_isomorphisms_top
  exact llp_eq_of_wfs (isomorphisms Obj.{w}) ⊤

/-- The singleton identity generator has the isomorphisms as its generated left class. -/
lemma generator_llp : generator.{w}.rlp.llp = isomorphisms Obj.{w} := by
  rw [generator_rlp, top_llp]

/-- The singleton identity class is small. -/
local instance generator_isSmall : IsSmall.{w} generator.{w} := by
  dsimp only [generator]
  infer_instance

/-- The strict image of the singleton generator is small in the usual universe, by strict-image
smallness rather than smallness of the large codiscrete category's arrow type. -/
theorem generator_strictMap_isSmall :
    IsSmall.{w} (generator.{w}.strictMap (𝟭 Obj.{w})) :=
  isSmall_strictMap _ _

/-- The singleton identity class cofibrantly generates the counterexample model structure. -/
lemma cofibrantlyGenerated :
    IsCofibrantlyGenerated.{w} Obj.{w} generator.{w} generator.{w} where
  hasSmallObjectArgument_I := hasSmallObjectArgument_of_isLocallyPresentable _
  hasSmallObjectArgument_J := hasSmallObjectArgument_of_isLocallyPresentable _
  cofibrations_eq := generator_llp.symm
  trivialCofibrations_eq := trivialCofibrations_eq.trans generator_llp.symm

/-- The counterexample source model category is combinatorial with singleton identity generators. -/
lemma combinatorial : IsCombinatorialModel.{w} Obj.{w} generator.{w} generator.{w} where
  isCofibrantlyGenerated := cofibrantlyGenerated
  isLocallyPresentable := inferInstance

/-- The essential image of the singleton identity contains every identity arrow. -/
lemma mem_map_id (X : Type w) :
    (generator.{w}.map (𝟭 Obj.{w})) (𝟙 (Codiscrete.mk X)) := by
  refine ⟨point, point, 𝟙 point, ⟨PUnit.unit⟩, ?_⟩
  exact ⟨Arrow.isoMk' _ _ (Codiscrete.iso _ _) (Codiscrete.iso _ _) (by subsingleton)⟩

/-- Package each identity arrow as an element of the essential image's underlying set. -/
def identityArrow (X : Type w) : (generator.{w}.map (𝟭 Obj.{w})).toSet :=
  ⟨Arrow.mk (𝟙 (Codiscrete.mk X)), mem_map_id X⟩

/-- Distinct types give distinct packaged identity arrows. -/
lemma identityArrow_injective : Function.Injective (identityArrow.{w}) := by
  intro X Y h
  have h' := congrArg (fun f : (generator.{w}.map (𝟭 Obj.{w})).toSet ↦ f.val.left.as) h
  exact h'

/-- The identity adjunction satisfies the strict-image acyclicity hypothesis, since every map is a
weak equivalence. -/
lemma acyclicity :
    (generator.{w}.strictMap (𝟭 Obj.{w})).rlp.llp ≤
      (weakEquivalences Obj.{w}).inverseImage (𝟭 Obj.{w}) :=
  le_top

/-- The essential image of the singleton identity is not literally `w`-small. Smallness would give
an injection from `Type w` into a `w`-small type, contradicting `not_small_type`. -/
theorem generator_map_not_isSmall : ¬ IsSmall.{w} (generator.{w}.map (𝟭 Obj.{w})) := by
  intro h
  let _ := h
  have hs : Small.{w} (Type w) := small_of_injective identityArrow_injective
  exact not_small_type.{w, w} hs

end CodiscreteCounterexample

section StrictCombinatorialConsumer

open CodiscreteCounterexample

/-- Reinstall the explicit model structure after leaving its defining namespace. -/
local instance counterexampleModel : ModelCategory Obj.{w} := model

/-- Reinstall smallness of the singleton generator for the concrete application. -/
local instance counterexampleGeneratorSmall : IsSmall.{w} generator.{w} := by
  dsimp only [generator]
  infer_instance

/-- The combinatorial recognition theorem applies to the large codiscrete category in its usual
universe `w`; no object-universe inflation or essential-image smallness is used. -/
theorem codiscrete_rightInduced_combinatorial :
    ∃ (MC : ModelCategory Obj.{w})
        (hI : (generator.{w}.strictMap (𝟭 Obj.{w})).IsSmall.{w})
        (hJ : (generator.{w}.strictMap (𝟭 Obj.{w})).IsSmall.{w}),
      @IsCombinatorialModel.{w} Obj.{w} _ MC
        (generator.{w}.strictMap (𝟭 Obj.{w}))
        (generator.{w}.strictMap (𝟭 Obj.{w})) hI hJ ∧
      @weakEquivalences _ _ MC.categoryWithWeakEquivalences =
        (@weakEquivalences _ _ model.categoryWithWeakEquivalences).inverseImage (𝟭 Obj.{w}) := by
  obtain ⟨MC, hI, hJ, hMC, hW, _⟩ :=
    exists_rightInduced_combinatorial_strictMap
      (M := Obj.{w}) (C := Obj.{w}) (I := generator.{w}) (J := generator.{w})
      combinatorial Adjunction.id acyclicity
  exact ⟨MC, hI, hJ, hMC, hW⟩

end StrictCombinatorialConsumer

#check @exists_rightInduced_of_strictMap
#check @exists_rightInduced_iff_strictMap
#check @exists_rightInduced_cofibrantlyGenerated_iff_strictMap
#check @exists_rightInduced_combinatorial_strictMap
#check @type_rightInduced_cofibrantlyGenerated
#check @CodiscreteCounterexample.combinatorial
#check @CodiscreteCounterexample.generator_strictMap_isSmall
#check @CodiscreteCounterexample.acyclicity
#check @CodiscreteCounterexample.generator_map_not_isSmall
#check @codiscrete_rightInduced_combinatorial

#print axioms CategoryTheory.MorphismProperty.isSmall_of_hasSmallObjectArgument
#print axioms HomotopicalAlgebra.exists_rightInduced_of_strictMap
#print axioms HomotopicalAlgebra.exists_rightInduced_iff_strictMap
#print axioms HomotopicalAlgebra.exists_rightInduced_cofibrantlyGenerated_iff_strictMap
#print axioms HomotopicalAlgebra.exists_rightInduced_combinatorial_strictMap
#print axioms HomotopicalAlgebra.InducedGeneratorsConsumer.type_rightInduced_cofibrantlyGenerated
#print axioms CodiscreteCounterexample.combinatorial
#print axioms CodiscreteCounterexample.generator_strictMap_isSmall
#print axioms CodiscreteCounterexample.acyclicity
#print axioms CodiscreteCounterexample.generator_map_not_isSmall
#print axioms codiscrete_rightInduced_combinatorial

end HomotopicalAlgebra.InducedGeneratorsConsumer
