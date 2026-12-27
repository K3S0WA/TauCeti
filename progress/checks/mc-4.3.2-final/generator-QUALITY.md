# MC §4.3.2 generator final quality pass

Scope: `TauCeti/CategoryTheory/Category/Cat/Generating.lean` and
`TauCeti/AlgebraicTopology/ModelCategory/Cat/Generators.lean`, with the ordinary-import
`IntegrationConsumer.lean`. The direct head is included only as the canonical dependency used
for proof deduplication; this is not a claim of the full integrated target.

Quality pass:

- Q1 Mathlib duplicates: checked — searched the pinned Mathlib for the four generator names,
  `CofibrationGenerator`, the two rlp characterizations, the class-package theorem names and
  the elementary isofibration/equivalence criterion. No implementation was found. Existing
  APIs used rather than duplicated are `ComposableArrows.mk₁`, `Limits.parallelPair`,
  `WalkingIso.fromIso`, `ULiftHomULiftCategory.equiv`, `Cat.isLocallyFinitelyPresentable`,
  `Cat.isFinitelyPresentable_of_finCategory`, `MorphismProperty.ofHoms`, the small-object
  presentability instance and `Functor.IsIsofibration`. The only duplicated proof found across
  the two heads was removed: the public generator specialization now delegates to
  `CanonicalModel.isIsofibration_and_isEquivalence_iff`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched exact base
  `798ebb9af0db5b45bb584c8c438ef6dbe52c8d3a`, the direct committed head and current public
  GitHub open-PR metadata (2026-12-27 16:28 UTC). The only base analogue is the different
  marked-simplicial-set generator API. Open-PR searches for
  `isIsofibration_and_isEquivalence_iff` and `pointToWalkingIso` returned zero results;
  broader `Cat generators` results were spectra stabilization and accessible products, not
  this construction. The generator theorem's name and statement are intentionally retained
  as public API, but its proof is now the one direct canonical proof.
- Q3 Hypotheses: checked — the theorem-by-theorem audit below covers every theorem and lemma,
  including private helpers. Explicit counterexamples are given where a logical premise can
  be omitted. Four combined-package subitems are marked `declined` individually.
- Q4 Section variables: checked — the only section variable is universe `v`, which occurs in
  every declaration's `Cat.{v,v}` or lifted finite-category type. The four declarations in
  `Cat/Generators.lean` share `[ModelCategory Cat.{v,v}]`; each uses its lifting/factorization
  laws. Warning-fatal replay and scoped lint remain the executable confirmation.
- Q5 Proofs of at most 50 lines: checked — actual declaration-span scan, including docstrings,
  gives maxima 49 for `Generating.lean` (108 scanned declarations) and 15 for
  `Cat/Generators.lean` (8 declarations). No `set_option`, `sorry`, new axiom, `native_decide`
  or anonymous example occurs. The longest declaration is the 49-line
  `hasLiftingProperty_pointToWalkingIso_iff`.

## Theorem-by-theorem Q3

Variables that provide the objects, arrows, equalities or isomorphisms needed to form a
statement are marked `n/a (typing data)`, not misdescribed as counterexamples. Every theorem
not listed under a premise-specific row is unconditional.

| Declaration | Audit |
|---|---|
| `arrowFunctor_map`, `arrowFunctor_obj_zero`, `arrowFunctor_obj_one` | checked: definitional equalities; no logical hypotheses. |
| `twoPointFunctor_obj_zero`, `twoPointFunctor_obj_one` | checked: definitional equalities; no logical hypotheses. |
| `parallelPairFunctor_obj_zero`, `parallelPairFunctor_obj_one`, `parallelPairFunctor_map_left`, `parallelPairFunctor_map_right` | checked: definitional equalities; no logical hypotheses. |
| `walkingIsoFunctor_obj_zero`, `walkingIsoFunctor_obj_one`, `walkingIsoFunctor_map_hom`, `walkingIsoFunctor_map_inv` | checked: definitional equalities; no logical hypotheses. |
| `emptyFunctor_ext` | checked: arbitrary functors are the only data; empty-source elimination needs no premise. |
| `pointFunctor_ext`, `twoPointFunctor_ext`, `arrowFunctor_ext`, `parallelPairFunctor_ext`, `walkingIsoFunctor_ext` | checked: extensionality for an arbitrary functor; no logical hypotheses. |
| `arrowCatUp_down`, `parallelPairUp_down`, `walkingIsoUp_down` | checked: strict universe-lift identities; no logical hypotheses. |
| `arrowFunctor_eqToHom_comp`, `arrowFunctor_comp_eqToHom` | n/a (typing data): `h` and `f` form the transported arrow whose functor is compared. |
| `walkingIsoFunctor_eqToIso_comp`, `walkingIsoFunctor_comp_eqToIso` | n/a (typing data): `h` and `e` form the transported isomorphism. |
| `arrowFunctor_eq_of_obj`, `walkingIsoFunctor_eq_of_obj` | n/a (typing data): the two object equalities form the source/target transports in the statement. |
| `pointFunctor_comp`, `twoPointFunctor_comp`, `arrowFunctor_comp`, `parallelPairFunctor_comp`, `walkingIsoFunctor_comp` | checked: arbitrary postcomposition laws; no logical hypotheses. |
| `twoPointToArrow_arrowFunctor`, `parallelPairToArrow_arrowFunctor`, `pointToWalkingIso_walkingIsoFunctor` | checked: elementary composition laws; no logical hypotheses. |
| `exists_map_eq_of_arrow_lift` | checked: `h₀`, `h₁` are typing data. Without `hR`, take the unique functor from the trivial one-object group to the one-object group `ℤ/2`, and `f` the nontrivial automorphism. The other data exist, but no arrow maps to `f`. |
| `eq_of_parallelPair_lift` | checked: without `hL`, take `X` the walking parallel pair, `f` its left arrow, `g` its right arrow and `L = arrowFunctor f`; all other data remain and `f ≠ g`. |
| `exists_isoLift_of_walkingIso_lift` | checked: `h₀` is typing data. Without `hR`, the same trivial-group to `ℤ/2` functor and nontrivial base isomorphism have no isomorphic lift with the required image. |
| `hasLiftingProperty_emptyToPoint_iff` | checked: exact equivalence with object-surjectivity; no extra premise. |
| `hasLiftingProperty_twoPointToArrow_iff` | checked: exact equivalence with fullness; no extra premise. |
| `hasLiftingProperty_parallelPairToArrow_iff` | checked: exact equivalence with faithfulness; no extra premise. |
| `hasLiftingProperty_pointToWalkingIso_iff` | checked: exact equivalence with the isofibration condition; no extra premise. |
| `emptyToPoint_mem_cofibrationGenerators`, `twoPointToArrow_mem_cofibrationGenerators`, `parallelPairToArrow_mem_cofibrationGenerators`, `pointToWalkingIso_mem_fibrationGenerators` | checked: constructor membership witnesses; no logical hypotheses. |
| `isIsofibration_and_isEquivalence_iff` | checked: exact equivalence for an arbitrary functor; no extra premise and no duplicated proof. |
| `rlp_cofibrationGenerators_iff`, `rlp_cofibrationGenerators_iff_isIsofibration_and_isEquivalence`, `rlp_fibrationGenerators_iff` | checked: exact rlp characterizations; no extra premise. |
| `mem_isofibrationEquivalences_iff`, `mem_isofibrations_iff` | checked: membership in a definition by a proposition; no logical hypotheses. |
| `cofibrations_eq_of_trivialFibrations_eq` | checked: `[ModelCategory Cat]` supplies the classes/lifting laws. Without `htf`, use the model structure with all functors as cofibrations and weak equivalences and only isomorphisms as fibrations. Its cofibrations are all functors, whereas the fixed generated class excludes the non-object-injective fold from the discrete two-point category to the point. |
| `trivialCofibrations_eq_of_fibrations_eq` | checked: without `hf`, the same countermodel has every functor as a trivial cofibration; the fixed generated class excludes that same equivalence because it is not injective on objects. |
| `isCofibrantlyGenerated_of_class_eq` — `htf` omitted, `hf` retained | declined: no second model structure on `Cat` with the same fibration class but a different trivial-fibration class was constructed; the retained equality is used to identify the left class. |
| `isCofibrantlyGenerated_of_class_eq` — `hf` omitted, `htf` retained | declined: no model structure with the same trivial-fibration class but a different fibration class was constructed; the retained equality identifies the trivial cofibrations. |
| `isCombinatorialModel_of_class_eq` — `htf` omitted, `hf` retained | declined: same countermodel gap as the preceding cofibrant-generation item; local finite presentability and small-object inputs do not repair an unidentified cofibration class. |
| `isCombinatorialModel_of_class_eq` — `hf` omitted, `htf` retained | declined: same countermodel gap as the preceding cofibrant-generation item; local finite presentability does not identify the trivial cofibrations. |

All definitions and instances were also reviewed. Their arguments are indices, categories or
functors required to form the defined object; none hides an additional mathematical premise.
In particular `CofibrationGenerator.finitelyPresentable_source (i)` has no typeclass premise
beyond the explicitly constructed finite source, and both small-object instances quantify over
an arbitrary generator together with its membership witness.
