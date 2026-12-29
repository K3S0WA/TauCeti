# TauCeti#73735 repair: fresh quality pass

Roadmap: ModelCategoryTheory

Quality pass:
- Q1 Mathlib duplicates: checked — searched the active Mathlib source by name and statement for strict retractions of equivalences, normalized quasi-inverses, initial objects of `Cat`, isofibration lifts, retracts of functors, mapping cylinders/paths of functors, and a model structure on `Cat`. Reused `Function.extend`, `Function.Injective.extend_apply`, `Functor.copyObj`, `Functor.map_preimage`, `Functor.Faithful.of_comp_eq`, `MorphismProperty.of_retract`, `mono_iff_injective`, `epi_iff_surjective`, `Function.isEmpty`, and `Function.injective_of_subsingleton`; no duplicate was found.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched current main by names and defining formulas, including private helpers, and searched open-PR titles/descriptions through GitHub's API for isofibrations, strict retractions, mapping cylinders, and model structures on `Cat`. #70400 is about equifiers, #72922 about CW domination, #73635/#67561/#71956/#59133 about cochain/topological/spectral cylinders, and #59133 about spectra; none duplicates the categorical constructions here. The current PR is #73735 itself.
- Q3 Hypotheses: checked — every public and private signature was inspected with `#check`, including instance arguments. The counterexamples below satisfy all the other stated hypotheses. Equality hypotheses that make a transported morphism or chosen construction well-typed are marked “needed to state” only after inspecting that use.
- Q4 Section variables: checked — `--wfail` passes on every changed module. Separate signature checks show that `rezkBaseIso` through `rezkObj_over` have only `[EssSurj]`, while `rezkLiftFunctor` and its triangle lemmas have only `[IsEquivalence]`; no redundant instance is captured. The large-universe instances `Cat.{0,1}` elaborate.
- Q5 Proofs of at most 50 lines: checked — all changed proofs are at most 33 lines including their declaration headers; all lines in the changed files are at most 100 Unicode characters.

## Q3 models and notation

- `1` is the terminal category, with object `*`; `∅` is empty; `2d` is the discrete category on `{0,1}`.
- `E` is the codiscrete category on `{0,1}`: exactly one morphism exists between each ordered pair. `qE : E ⟶ 1` is the unique functor, `jE : 1 ⟶ E` sends `*` to `0`, and `jE' : 1 ⟶ E` sends `*` to `1`. `qE` is full, faithful, surjective on objects, an equivalence and an isofibration. `jE` is injective on objects, full, faithful and essentially surjective, hence an equivalence, but is not an isofibration: the isomorphism `0 ≅ 1` has no lift to `1`. It is also not surjective on objects.
- `G` is the one-object groupoid `B C2`, with endomorphisms `{e,s}`, `s ≠ e`, `s² = e`. `zG : G ⟶ 1` is the unique functor, and `jG : 1 ⟶ G` is the inclusion of the trivial subgroup. `zG` is not faithful (`e,s` both map to `e`); `jG` is not full (`s` is not in its image).
- `q2 : 2d ⟶ 1` is the unique functor and `dE : 2d ⟶ E` is the identity on objects. `q2` is not injective on objects. The unique `e0 : ∅ ⟶ 1` is vacuously injective on objects and an isofibration, but is neither essentially surjective nor an equivalence.

## The five retract theorems: both omissions, with functors

For the first example in each row, take `f = g` and the identity retract, so every hypothesis except the property of `g` holds. For the second, delete the retract; the displayed `g` has the required property but `f` does not.

- `faithful_toFunctor`: with identity retract use `f = g = zG`; without retract use `f = zG`, `g = id G`.
- `essSurj_toFunctor`: with identity retract use `f = g = e0`; without retract use `f = e0`, `g = id 1`.
- `full_toFunctor`: with identity retract use `f = g = jG`; without retract use `f = jG`, `g = id G`.
- `isIsofibration_toFunctor`: with identity retract use `f = g = jE`; without retract use `f = jE`, `g = id E`.
- `isEquivalence_toFunctor`: with identity retract use `f = g = e0`; without retract use `f = e0`, `g = id 1`.

The private `map_lift_of_retract` needs `d`, `hz` and `e` to type its transported maps and `retractLift`. Its `hx` cannot be omitted: on the identity retract of `id G`, put `k = e`, `x = s`, and all three object equalities equal to `rfl`; then the transported lift is `s`, not `e`.

## Concrete categories: both omissions, with functions

Work in the concrete category `Type`.

- Injective stability: `c : Bool ⟶ 1` sends both `false` and `true` to `*`. The identity retract on `f = g = c` satisfies the retract hypothesis but `c` is not injective. Without the retract, take `f = c` and `g = id Bool`.
- Surjective stability: `e : ∅ ⟶ 1` is not surjective. The identity retract on `f = g = e` satisfies the retract hypothesis. Without the retract, take `f = e` and `g = id 1`.

## Lifting theorems and their private helpers

For `hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration`:

- Without injectivity: `i = q2`, `p = qE`, `U = dE`, `V = id 1`. The square commutes and `p` is a trivial fibration. A lift chooses one object of `E`, so its upper triangle cannot be `dE`, which distinguishes `0` and `1`.
- Without isofibration: `i = e0`, `p = jE`, `U = id ∅`, `V = jE'`. Here `i` is injective and `p` is an equivalence; the unique possible lift has lower triangle `jE`, not `jE'`.
- Without equivalence: `i = p = e0`, `U = id ∅`, `V = id 1`; `p` is an isofibration but no functor `1 ⟶ ∅` exists.

For `hasLiftingProperty_of_trivialCofibration`:

- Without injectivity: `i = p = qE`, `U = id E`, `V = id 1`; `i` is an equivalence and `p` an isofibration, but a one-object lift cannot have upper triangle `id E`.
- Without equivalence: `i = p = e0`, `U = id ∅`, `V = id 1`; `i` is injective and `p` an isofibration, but no lift exists.
- Without isofibration: `i = p = jE`, `U = id 1`, `V = id E`; `i` is injective and an equivalence, but the unique functor `E ⟶ 1` has lower triangle constant at `0`, not `id E`.

The same examples justify injectivity in `liftObj_inclusion`, `trivialFibrationLift_inclusion_comp`, `rezkObj_inclusion`, and `rezkLiftFunctor_inclusion_comp`; for the latter three use `i = p = qE`, `U = id E`, `V = id 1`. The lower-triangle lemmas correctly omit injectivity. `hpSurj` is necessary for a total `liftObj`: with `B = 1` and `X = ∅` there is no fallback function `1 ⟶ ∅`. Fullness and faithfulness are needed to state `trivialFibrationLift`, which uses `preimage` and `Faithful.div`; its other hypotheses occur in that definition.

For `liftObj_eq`, omitting `sq` is false: on `2d` take `i = p = U = id` and let `V` swap `0,1`; object surjectivity holds, but at `0` the left side is `0` and the right side is `1`. The same noncommuting data explains why `rezkBaseIso` cannot be formed without `sq`; the later Rezk definitions take `sq` precisely because they use this isomorphism. Essential surjectivity is needed for the normalized inverse: `∅ ⟶ 1` has no object preimage at `*`. The isofibration instance in the Rezk choices is necessary: for `i = p = jE`, `U = id 1`, `V = id E`, the base isomorphism `0 ≅ 1` at the object outside the strict image has no lift through `jE`.

## Strict retractions, isofibrations, `EqToHom`, and initial objects

- Every declaration from `inverseObj` through `inverseObjIso` needs essential surjectivity for its specified preimage; `e0 : ∅ ⟶ 1` has none. `inverse` and `map_inverse_map` need `IsEquivalence` to state the functor `inverse`, whose map uses `F.preimage` and whose functor laws use fullness and faithfulness.
- For `inverseObj_eq_of_exists` and `inverseObjIso_eq_eqToIso`, use `F = jE` at the outside object `1`: the normalized inverse chooses `0`, and `0 ≅ 1` is not an equality isomorphism. In `inverseObjIso_inclusion`, injectivity is needed to state the displayed `inverseObj_inclusion` equality proof.
- For `inverseObj_inclusion`, `inverse_map_inclusion`, and `inverse_comp_inclusion`, use `F = qE`. It is an equivalence but not injective on objects; a normalized quasi-inverse chooses just one of `0,1`, so strict normalization cannot hold at both, and `E ⋙ inverse` cannot equal `id E`. The same model covers the injectivity argument of the Rezk inclusion lemmas above.
- `of_isDiscrete`: `jE : 1 ⟶ E` is not an isofibration when `E` is not discrete. In `obj_surjective`, `e0` is an isofibration but not essentially surjective or surjective; `jE` is essentially surjective but neither an isofibration nor surjective.
- `chooseIsoLiftObj` and `chooseIsoLift` use `exists_iso_lift_dom` to define the selected data; `chooseIsoLift_hom` is false for `jE` applied to `0 ≅ 1`, since no such lift exists. Thus their isofibration instance is not redundant.
- `heq_of_map_heq_of_faithful`: `zG` sends `e,s` to the same map but is not faithful. For the source equality, use a category with objects `a,a',b`, unique maps `f : a ⟶ b`, `g : a' ⟶ b`, and distinct singleton hom types for these two maps; the unique functor to `1` is faithful and identifies the maps, but `f ≍ g` is false. Reverse all arrows for the target equality. The equalities are therefore not consequences of faithfulness.
- `isEmpty_of_isInitial`: `1` is not initial and is not empty, so the initiality hypothesis is necessary.

## Declaration-by-declaration hypothesis index

The letters below refer only to the fully written examples above, not to a generic assertion that a premise is necessary.

### `ModelCategory/Cat.lean`

- `equivalences`, `injectiveOnObjects`, `isofibrations`, `mem_equivalences_iff`, `mem_injectiveOnObjects_iff`, `mem_isofibrations_iff`: no premises beyond the categories and morphisms needed to state them.
- `equivalences.HasTwoOutOfThreeProperty.comp_mem`: dropping `hf` is refuted by `f = e0`, `g = id 1`; dropping `hg` by `f = id ∅`, `g = e0`. In both, the other premise holds and the composite is `e0`, not an equivalence.
- `of_postcomp`: dropping `hg` is refuted by `f = j2 : 1 ⟶ 2d`, `g = q2`: the composite is `id 1`, but `g` and the conclusion `f` are not equivalences. Dropping `hfg` is refuted by `f = e0`, `g = id 1`.
- `of_precomp`: dropping `hf` is again refuted by `f = j2`, `g = q2`, now with conclusion `g = q2` false; dropping `hfg` by `f = id ∅`, `g = e0`.
- `cylinderFactorization`, `pathFactorization`, their six equations, and both `HasFactorization` instances: no removable premises. The universe distinction is intentional: the cylinder API was checked at `Cat.{0,1}`; the mapping path and model structure remain at `Cat.{0,0}`.
- `injectiveOnObjects.IsStableUnderRetracts.of_retract`: dropping object injectivity of `g` is refuted by the identity retract on `f = g = q2`; dropping the retract by `f = q2`, `g = id 2d`.
- `equivalences.IsStableUnderRetracts.of_retract` and `isofibrations.IsStableUnderRetracts.of_retract`: respectively use the `e0` and `jE` identity-retract examples, and `g = id 1`, `g = id E` without the retract.
- `liftObj`: `hpSurj` is kept; `B = 1`, `X = ∅` gives no total fallback function.
- `liftObj_eq`: `hpSurj` is needed by `liftObj`; dropping `sq` is the swapping-endofunctor example on `2d`.
- `liftObj_inclusion`: `hpSurj` is needed by `liftObj`; dropping injectivity is `i = p = qE`, `U = id E`, `V = id 1`, where one chosen preimage cannot equal both `0` and `1`.
- `trivialFibrationLift` and `trivialFibrationLift_comp`: `sq` and `hpSurj` are used in the object formula. Fullness is refuted by `i = p = q2`, `U = id 2d`, `V = id 1` (`p` is surjective and faithful but not full, and no strict lift exists); faithfulness by `i = id G`, `p = zG`, `U = id G`, `V = id 1` (`p` is surjective and full but not faithful, and no strict lift exists).
- `trivialFibrationLift_inclusion_comp`: all premises of the functor are retained for the same reasons; injectivity is refuted by the `qE` square above.
- `hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration`: `hi` and the two components of `hp` have the three separate lifting counterexamples above.
- `rezkBaseIso`: essential surjectivity is required by `inverseObj`; dropping `sq` is the swap on `2d`, for which the required base isomorphism does not exist.
- `rezkLift`, `rezkObj`, `rezkIso`: essential surjectivity and `sq` are required by `rezkBaseIso`; the isofibration premise is refuted by `i = p = jE`, `U = id 1`, `V = id E` at `b = 1`.
- `rezkObj_inclusion`: the preceding premises are retained; dropping injectivity is the `qE` square, where `rezkObj` cannot normalize to both objects.
- `rezkIso_hom` and `rezkObj_over`: essential surjectivity, `sq`, and isofibration are retained for the immediately preceding reasons; no injectivity is assumed.
- `rezkLiftFunctor` and `rezkLiftFunctor_comp`: `IsEquivalence` is required by `inverse`; the isofibration and `sq` premises are those of `rezkObj`. The lower triangle has no injectivity premise.
- `rezkLiftFunctor_inclusion_comp`: those premises are retained, and dropping injectivity is the `qE` square with no strict upper triangle.
- `hasLiftingProperty_of_trivialCofibration`: injectivity and equivalence of `i`, and isofibration of `p`, have the three separate counterexamples above.
- `categoryWithWeakEquivalencesCat`, `categoryWithCofibrationsCat`, `categoryWithFibrationsCat`, `modelCategory`, `weakEquivalences_eq`, `cofibrations_eq`, `fibrations_eq`, `isCofibrant`, `isFibrant`, and the private `toPoint`: no removable mathematical premises beyond the category `C` or the universe needed to state the declaration.

### `Equivalence/StrictRetraction.lean`

- `inverseObj` and `inverseObjIso`: `[F.EssSurj]` is kept because `e0` has no preimage at `*`; no equivalence is assumed.
- `inverseObj_eq_of_exists`: essential surjectivity is retained; dropping `h` is `F = jE` at `b = 1`, where the selected object is `0`, not `1`.
- `inverseObj_inclusion`: essential surjectivity is retained; dropping `hi` is `F = qE`, whose one selected preimage cannot equal both objects.
- `inverseObjIso_eq_eqToIso`: essential surjectivity is retained; dropping `h` is the same `jE` example, where `0 ≅ 1` is not `eqToIso`.
- `inverseObjIso_inclusion`: essential surjectivity is retained, and `hi` is needed to state the displayed equality proof `inverseObj_inclusion F hi a`.
- `inverse`, `inverse_obj_apply`, and `map_inverse_map`: `[F.IsEquivalence]` is needed by `inverse` and its `preimage` map formula; there is no separate essential-surjectivity or injectivity premise.
- `inverse_map_inclusion`: equivalence is needed by `inverse`; dropping `hi` is `F = qE`, for which strict normalization cannot hold at both objects.
- `inverse_comp_inclusion`: equivalence is needed by `inverse`; dropping `hi` is `F = qE`, for which `F ⋙ inverse F` is constant on objects and cannot equal `id E`.

### `Category/Cat/Retract.lean`

- `faithful_toFunctor`, `essSurj_toFunctor`, `full_toFunctor`, `isIsofibration_toFunctor`, `isEquivalence_toFunctor`: each class premise and retract premise has its own pair of explicit examples in the table above.
- `retractLift`: the retract `h` defines the two transport functors and `e` is needed to give the result type `a ⟶ a'`.
- `map_lift_of_retract`: `d` and `hz` type the two ends of `hx`, `e` types `retractLift`, and dropping `hx` is the identity-retract example on `id G` with `k = e`, `x = s`.

### `FiberedCategory/Isofibration.lean`

- `chooseIsoLiftObj` and `chooseIsoLift`: `[p.IsIsofibration]` is the input to the defining `exists_iso_lift_dom`; `jE` has no lift of `0 ≅ 1`, so the specified choice is not available without it.
- `chooseIsoLift_hom`: the same `jE` example makes the conclusion false without the isofibration premise.
- `of_isDiscrete`: dropping `[IsDiscrete D]` is refuted by `jE : 1 ⟶ E`.
- `obj_surjective`: dropping essential surjectivity is `e0`; dropping isofibration is `jE`, which is essentially surjective but not surjective on objects.

### `EqToHom.lean`, `Category/Cat/Initial.lean`, and `MorphismProperty/Concrete.lean`

- `heq_of_map_heq_of_faithful`: faithfulness is refuted by `zG` with `e,s`; `ha` is refuted by the displayed faithful functor on the two-source singleton-hom category, and `hb` by its opposite.
- `isEmpty_of_isInitial`: dropping `h` is refuted by `C = 1`.
- `injective_isStableUnderRetracts.of_retract`: the property of `g` is refuted by the identity retract on `c : Bool ⟶ 1`; the retract is refuted by `f = c`, `g = id Bool`.
- `surjective_isStableUnderRetracts.of_retract`: the property of `g` is refuted by the identity retract on `e : ∅ ⟶ 1`; the retract by `f = e`, `g = id 1`.

### `Functor/MappingCylinder.lean`

- `MappingCylinder`, `MappingCylinder.inclusion`, `MappingCylinder.projection`, `inclusion_obj`, `inclusion_map_hom`, `projection_obj_inl`, `projection_obj_inr`, `projection_map`, `inclusion_comp_projection`, `inclusion_obj_injective`, `projection_obj_surjective`, `full_projection`, `faithful_projection`, `essSurj_projection`, `isEquivalence_projection`, `isIsofibration_projection`: only the source/target categories and the functor `F` occur; there are no mathematical premises to remove.
- `MappingPathObject`, `MappingPath`, `MappingPath.inclusion`, `MappingPath.projection`, `inclusion_obj`, `inclusion_map_hom`, `projection_obj`, `projection_map`, `inclusion_comp_projection`, `inclusion_obj_injective`, `full_inclusion`, `faithful_inclusion`, `essSurj_inclusion`, `isEquivalence_inclusion`, `isIsofibration_projection`: likewise only `C`, `D`, their category structures, and `F` occur. The new `copyObj` body introduces no additional premise.
