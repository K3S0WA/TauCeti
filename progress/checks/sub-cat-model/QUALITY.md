# Quality pass — `pr/sub-cat-model`

Exact head: `b838936d0993d1e237a62dac3890405d3a1809a0`.
Exact upstream base: `4deea3d41f597524d7b6cdd6b61674423567a762`.
Exact scope: three files, **+1063/−0**:
`TauCeti/AlgebraicTopology/ModelCategory/Cat.lean` (859 lines),
`TauCeti/CategoryTheory/Functor/Retract.lean` (174), and
`TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean` (+30).
The branch contains the canonical model structure and bifibrancy only. It contains no properness,
`Cat/Generating.lean`, `Cat/Generators.lean`, combinatoriality, Consumer/Checks/Examples module or
anonymous example.

Quality pass:
- Q1 Mathlib duplicates: **checked** — exact names and statement forms were searched in pinned
  Mathlib. `cylinderFactorization`, `pathFactorization`, `faithful_of_retract`, `full_of_retract`,
  `essSurj_of_retract` and `injective_isStableUnderRetracts` are absent. Existing
  `InducedCategory`, `MorphismProperty.injective`, `inverseImage`, `RetractArrow`,
  `Functor.IsIsofibration`, and the concrete-category API are consumed, not copied. The model and
  lifting proofs reuse the accepted MC §4.3.2 argument, with the tenth-note changes rather than a
  second construction.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — upstream
  `4deea3d41f597524d7b6cdd6b61674423567a762` has no `CategoryTheory.Cat.CanonicalModel`, factorization,
  strict-surjectivity or retract declarations. A generic `CanonicalModel` substring hit was inspected
  and is unrelated (`CanonicalModelBridges` and modal logic). Statement searches found only the
  existing isofibration constructor and the distinct effective-epi retract theorem. Open-PR searches
  for `IsIsofibration.obj_surjective`, `cylinderFactorization`, `full_of_retract`, and
  `pr/sub-cat-model` each returned `total_count = 0`, `incomplete_results = false`.
- Q3 Hypotheses: **checked** — every declaration and instance is covered below, including private
  lifting helpers and concrete-category instances. No hidden `IsEquivalence`, properness,
  combinatoriality, small-object, cell-complex, cofibrant-source or additional model-category premise
  is present. Entries that do not construct a minimality counterexample say `declined` and identify
  the exact use of each premise. No numerical counterexample is claimed without being checked.
- Q4 Section variables: **checked** — the cylinder and path constructions use independent
  `v₁ v₂ u₁ u₂` with general `C` and `D`, while only the factorizations and model structure use
  `Cat.{v,v}`. The ordinary consumer instantiates them at `𝟭 (Type 0)`, checking the usual large
  category of sets, and separately instantiates the model at `Cat.{0,0}`. `injectiveOnObjects` is
  literally `(MorphismProperty.injective (Type v)).inverseImage Cat.objects`; its retract stability
  follows by unfolding once and using inverse images. `modelCategory` has no `@[expose]`; all five
  class equations close with `(rfl)`. Warning-fatal build and scoped unused-variable/environment
  linters pass.
- Q5 Proofs of at most 50 lines: **checked** — actual declaration-span checker reports Cat
  **95 declarations/max 39**, functor retracts **5/max 43**, isofibration **25/max 22**, and the
  consumer **10/max 29**. `long_lines.py` passes on every source and the consumer. Cat is 859 lines
  and total additions are 1063, below the file and PR limits.

## Declaration-by-declaration Q3 audit

`n/a` below means no additional proposition or typeclass premise beyond the objects, categories,
functors, or structures displayed in the statement. `declined` means no minimality counterexample
was constructed; the precise use of the premises is recorded rather than claimed necessary without
an argument.

### Property classes, general cylinder and path constructions

- `equivalences`, `injectiveOnObjects`, `isofibrations`, `mem_equivalences_iff`,
  `mem_injectiveOnObjects_iff`, `mem_isofibrations_iff`: **n/a**. The first is equivalences, the
  second is exactly the concrete-injective inverse image along `Cat.objects`, and the third is the
  isofibration predicate; all three membership equations are `Iff.rfl`.
- `equivalences.HasTwoOutOfThreeProperty`: **n/a**. It uses only equivalence composition and the two
  cancellation instances, not a model-category hypothesis.
- `CylinderObjects`, `cylinderObjectMap`, `cylinderObjectMap_inl`, `cylinderObjectMap_inr`,
  `Cylinder`, `cylinderProjection`, `cylinderInclusion`, `cylinderInclusion_obj`,
  `cylinderInclusion_map`, `cylinderProjection_obj_inl`, `cylinderProjection_obj_inr`,
  `cylinderProjection_map_hom`, `cylinderInclusion_comp_projection`,
  `cylinderInclusion_obj_injective`, `cylinderProjection_obj_surjective`,
  `cylinderProjection_essSurj`, `cylinderProjection_full`, `cylinderProjection_faithful`,
  `cylinderProjection_isEquivalence`, `cylinderProjection_isIsofibration`, and
  `cylinderFactorization`: **n/a**. The source and target categories and `F : C ⥤ D` are arbitrary;
  no `Cat` or same-universe assumption is made until `cylinderFactorization` packages the result.
- `PathObject`, `Path`, `pathProjection`, `pathProjection_obj`, `pathProjection_map`,
  `pathInclusion`, `pathInclusion_obj`, `pathInclusion_map`, `pathInclusion_comp_projection`,
  `pathInclusion_obj_injective`, `pathInclusion_full`, `pathInclusion_faithful`,
  `pathInclusion_essSurj`, `pathInclusion_isEquivalence`, `pathProjection_isIsofibration`, and
  `pathFactorization`: **n/a**. Again the construction itself uses arbitrary categories and general
  universes. The fields `source`, `target`, and `iso` are documented, and the computation and
  isofibration equations are explicit.
- Both `HasFactorization` instances: **n/a**. They package exactly the preceding cylinder/path data.

### Public general retract API

- `injective_isStableUnderRetracts`: **declined** for alternative formulations. The instance uses
  `ConcreteCategory C FC` to evaluate morphisms on carriers and the retract equations; no stronger
  structure is introduced. It supplies the premise needed by the general inverse-image instance.
- `faithful_of_retract`, `full_of_retract`, `essSurj_of_retract`, and
  `IsIsofibration.of_retract`: **declined**. Each assumes only the corresponding property on the
  larger functor and a `RetractArrow`; no model structure or equivalence assumption is added. Their
  proofs use respectively faithful cancellation, full preimage construction, essential-image
  transport, and isofibrant lifting. These are public general lemmas, not private Cat-only helpers.

### Isofibration additions

- `IsIsofibration.obj_surjective`: **declined** for any stronger premise. It assumes `[p.EssSurj]`
  and `[p.IsIsofibration]`, lifts the resulting isomorphism to a literal object equality, and does
  **not** assume `[p.IsEquivalence]`.
- `isIsofibration_and_isEquivalence_iff`: **declined**. Forward uses only essential surjectivity and
  isofibration; backward uses strict object surjectivity to obtain essential surjectivity, then the
  full/faithful isofibration constructor. The `Type`/category structure is the only structure used.

### Trivial-fibration lifting

- `liftObj`, `liftObj_eq`, and `liftObj_inclusion`: **declined**. `hpSurj` chooses preimages off the
  image of `i`; the square equation handles the image; `hi` makes the normalized choice agree with
  the top functor on the image. These are exactly the premises used, not retained from the larger
  model argument for convenience.
- `trivialFibrationLift` and `trivialFibrationLift_comp`: **declined**. `hpSurj` supplies the object
  lift, while `[p.toFunctor.Full]` and `[p.toFunctor.Faithful]` supply and reflect the morphism lift
  and strict equality to the bottom functor.
- `heq_of_map_heq_of_faithful`: **declined**. Faithfulness is used to reflect heterogeneous equality
  after substituting equal endpoints; no fuller equivalence is required.
- `trivialFibrationLift_inclusion_comp`: **declined**. It additionally uses injectivity of `i` to
  identify the normalized object lift on the image, then faithful reflection to prove the upper
  triangle strictly.
- `hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration`: **declined**. Injectivity is used
  for strict normalization on the image; the isofibration supplies strict object surjectivity using
  only essential surjectivity, and equivalence supplies full/faithful lifting. No properness or
  combinatorial premise is used.

### Equivalence lifting and normalized inverses

- `equivalences.IsStableUnderRetracts`: **n/a**. It combines the three public retract lemmas for
  fullness, faithfulness and essential surjectivity.
- `isofibrations.IsStableUnderRetracts`: **n/a**. It applies the public isofibration retract lemma.
- `injectiveOnObjects.IsStableUnderRetracts`: **n/a**. After unfolding the definition once, it is
  the standard inverse-image instance applied to concrete-injective maps, not a hand-written
  duplicate of the retract argument.
- `inverseObj`, `inverseObjIso`, `inverseObj_inclusion`, `inverseObjIso_inclusion`, `inverse`,
  `inverse_obj_apply`, `inverseCounit`, `inverse_map_inclusion`, and `inverse_comp_inclusion`:
  **declined**. `[i.toFunctor.IsEquivalence]` supplies the quasi-inverse and counit. Injectivity is
  separately used to make the normalized inverse and counit strict on the image. The helper
  `inverse_obj_apply` merely exposes the chosen object computation.
- `rezkBaseIso`: **declined**. It uses the commutative square and the normalized inverse counit, not
  an extra fibrancy or properness premise.
- `chooseIsoLiftObj`, `chooseIsoLift`, and `chooseIsoLift_hom`: **declined**.
  `[p.toFunctor.IsIsofibration]` is exactly what supplies the lifted object and base-iso equation.
- `rezkLift`, `rezkObj`, `rezkIso`, `rezkObj_inclusion`, and `rezkIso_hom`: **declined**. The same
  isofibration is used away from the image; the normalized inverse and injectivity are used on it.
- `rezkLiftFunctor`, `rezkObj_over`, `rezkLiftFunctor_comp`, and
  `rezkLiftFunctor_inclusion_comp`: **declined**. Isofibration gives the base lift and the normalized
  inverse gives functoriality. Injectivity is used for strict agreement with the top functor, and the
  commutative square gives both triangle equations.
- `hasLiftingProperty_of_trivialCofibration`: **declined**. Injectivity and equivalence are used for
  the normalized inverse and strict upper triangle; isofibration is used for the lifted object and
  lower triangle. No `FibrantPullback`, right-properness, small-generator or combinatorial input is
  present.

### Model packaging and bifibrancy

- `categoryWithWeakEquivalencesCat`, `categoryWithCofibrationsCat`,
  `categoryWithFibrationsCat`, `modelCategory`, `canonicalModelCategory`,
  `weakEquivalences_modelCategory`, `cofibrations_modelCategory`, `fibrations_modelCategory`,
  `trivialCofibrations_modelCategory`, and `trivialFibrations_modelCategory`: **n/a**. They package
  exactly the preceding classes and proofs. `modelCategory` is not exposed; all class equations are
  `(rfl)`. Properness, generators and combinatoriality are deliberately absent.
- `isEmpty_initial`: **n/a**. Two distinct constant functors to the discrete two-object category show
  that the initial object of `Cat` has no objects.
- `isCofibrant`: **n/a**. It uses only that empty object type and the injective-on-objects
  characterization, not a model-specific extra premise.
- `toPoint`: **n/a**. It is the constant functor to the discrete point.
- `isIsofibration_toPoint`: **n/a**. It lifts every isomorphism out of the discrete point by
  subsingleton elimination.
- `isFibrant`: **n/a**. It combines that isofibration with `Cat.isTerminalDiscretePUnit` and the
  terminal fibration criterion. Every object is therefore both cofibrant and fibrant.
