# Quality pass for MC §6.2.6

Candidate: `7a2d5384fad2206cd77eb8a66eee2391487411ab` (working content reviewed again after that commit).

## Summary

- Q1 Mathlib duplicates: **checked** — the initial and final searches cover every declaration family, including private declarations, opposite/end forms, and substantial proof goals. No existing declaration duplicates the new construction. Existing coend, pullback-corner, adjunction, and class-equation APIs are used directly.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — the exact-base and open-PR searches in `reuse-initial.log` and `reuse-candidate.log` found no duplicate. The external HTT PR uses a different free-representable route because it lacks the two supplied adjoints; it is credited, not copied.
- Q3 Hypotheses: **declined** — no valid counterexample was constructed for weakening the supplied adjunctions, the model-class memberships, or the global pullback instance. Those inputs are explicitly identified below rather than falsely called necessary. All other hypotheses are classified, and no unused section variable was found.
- Q4 Section variables: **checked** — public signatures were inspected with `#check`. The shared covariant/contravariant equivalence variable sections contain only variables used by all three declarations in the family. No accidental `C₁`, accessibility, monoidal, or cofibrant-generation variables appear.
- Q5 Proofs of at most 50 lines: **checked** — every declaration is at most 50 lines. Two local 13-line equivalence bindings became private definitions, and three repeated lifting proofs now use one generic lemma. `review.py` reports no long proof or long step.

## Q3 classification notes

* **H0.** Category arguments and the displayed objects/maps are needed to state the definitions and computation lemmas. There is no additional mathematical hypothesis.
* **H1.** `HasCoend` is needed to state the chosen coend and its universal property. The parametrized adjunctions and their left-adjoint projections use the supplied objectwise hom equivalence; dropping it leaves a generally false adjunction claim.
* **H2.** The objectwise equivalences and compatibility equations in `coendNatTransEquiv` and `coendNatTransEquivOp` are needed respectively to define the maps and prove naturality/cowedge compatibility. Objectwise initiality in `isInitialCoend` is essential; for example, a coend of a noninitial constant object need not be initial.
* **H3.** `HasPullbacks C₁` is used by `P.isPullback.map ((evaluation _ _).obj d)`. An exact-instance weakening was attempted but did not satisfy Mathlib's `PreservesLimit` inference for the functor-category cospan; it is marked **declined**, not justified by a counterexample.
* **H4.** The left-Quillen instance and the class memberships are the inputs to the three corner axioms. The main theorem also uses both adjoints: `adjG` for one initial-object field and `adjH` for the other and all three lifting tests. No valid counterexample was constructed for dropping these inputs, so they are **declined**. `SmallCategory D`, accessibility of `C₁` and `C₂`, and colimits of `C₃` are needed to state the chosen model structures and coend.
* **H5.** The local coend instance uses exactly `SmallCategory D` and `HasColimitsOfSize C₃` through `hasCoend_of_essentiallySmall`.
* **H6.** The three repaired pre-existing declarations have unchanged statements and hypotheses. Their proofs now use the actual `IsLeftQuillen` constructor and `trivialCofibrations_le` field; there is no new hypothesis to reassess.

## Declaration-specific Q1–Q5

Evidence tags R1–R14 refer to sections in `reuse-candidate.log`; “initial log” includes open-PR and opposite/end searches. Every row also has checked Q4 (no accidental variables) and its checked Q5 declaration span.

| Declaration | Q1/Q2 evidence | Q3 | Q4/Q5 |
|---|---|---|---|

| `CategoryTheory.Functor.coendTensorDiagram` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensorDiagram_obj_obj` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensorDiagram_map_app_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 8 lines |
| `CategoryTheory.Functor.coendTensorDiagram_obj_map_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 7 lines |
| `CategoryTheory.Functor.coendTensorDiagram_obj_obj_map` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 9 lines |
| `CategoryTheory.Functor.coendTensor` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 5 lines |
| `CategoryTheory.Functor.coendTensor_obj_obj` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensorCowedge` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 5 lines |
| `CategoryTheory.Functor.coendTensorIsCoend` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 9 lines |
| `CategoryTheory.Functor.coendTensor.ι` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 5 lines |
| `CategoryTheory.Functor.coendTensor.ι_def` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensor.condition` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 10 lines |
| `CategoryTheory.Functor.coendTensor.hom_ext` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 7 lines |
| `CategoryTheory.Functor.coendTensor.desc` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 12 lines |
| `CategoryTheory.Functor.coendTensor.ι_desc` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 9 lines |
| `CategoryTheory.Functor.coendTensor.map` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensor.ι_map` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 15 lines |
| `CategoryTheory.Functor.coendTensor.map_left` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 7 lines |
| `CategoryTheory.Functor.coendTensor.map_right` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 9 lines |
| `CategoryTheory.Functor.isInitialCoend` | R3, R9, initial log; no duplicate | H2 (objectwise initiality is essential) | checked / 11 lines |
| `CategoryTheory.Functor.coendHom` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 29 lines |
| `CategoryTheory.Functor.coendFlipHom` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 27 lines |
| `CategoryTheory.Functor.coendHom_obj_obj_obj` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendHom_obj_obj_map` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendFlipHom_obj_obj_obj` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendFlipHom_obj_obj_map` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendHom_obj_map_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendHom_map_app_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendFlipHom_obj_map_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 6 lines |
| `CategoryTheory.Functor.coendFlipHom_map_app_app` | R1, R9, initial log; no duplicate | H0 (category/definitional inputs only) | checked / 17 lines |
| `CategoryTheory.Functor.coendNatTransEquiv` | R2, R10–R11; no duplicate | H2 (compatibility and coend inputs) | checked / 16 lines |
| `CategoryTheory.Functor.coendNatTransEquiv_apply_app` | R2, R9, R11; no duplicate | H2 (compatibility and coend inputs) | checked / 6 lines |
| `CategoryTheory.Functor.coendNatTransEquiv_symm_ι` | R2, R9, R11; no duplicate | H2 (compatibility and coend inputs) | checked / 21 lines |
| `CategoryTheory.Functor.coendNatTransEquivOp` | R2, R10–R11; no duplicate | H2 (compatibility and coend inputs) | checked / 22 lines |
| `CategoryTheory.Functor.coendNatTransEquivOp_apply_app` | R2, R9, R11; no duplicate | H2 (compatibility and coend inputs) | checked / 6 lines |
| `CategoryTheory.Functor.coendNatTransEquivOp_symm_ι` | R2, R9, R11; no duplicate | H2 (compatibility and coend inputs) | checked / 11 lines |
| `CategoryTheory.Functor.coendTensorHomEquiv` | private; R2, R10–R11; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 18 lines |
| `CategoryTheory.Functor.coendTensorHomCore` | private; R2, R10–R11; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 40 lines |
| `CategoryTheory.Functor.coendTensorHomAdjunction` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 22 lines |
| `CategoryTheory.Functor.coendTensorHomAdjunction_homEquiv_app` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 14 lines |
| `CategoryTheory.Functor.coendTensorHomAdjunction_homEquiv_symm_ι` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 12 lines |
| `CategoryTheory.Functor.coendTensor_isLeftAdjoint_obj` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 6 lines |
| `CategoryTheory.Functor.coendTensorFlipHomEquiv` | private; R2, R10–R11; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 17 lines |
| `CategoryTheory.Functor.coendTensorFlipHomCore` | private; R2, R10–R11; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 40 lines |
| `CategoryTheory.Functor.coendTensorFlipHomAdjunction` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 22 lines |
| `CategoryTheory.Functor.coendTensorFlipHomAdjunction_homEquiv_app` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 14 lines |
| `CategoryTheory.Functor.coendTensorFlipHomAdjunction_homEquiv_symm_ι` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 12 lines |
| `CategoryTheory.Functor.coendTensor_isLeftAdjoint_flip_obj` | R4, R10–R11, initial log; no duplicate | H1–H2 (coend and adjunction inputs) | checked / 8 lines |
| `CategoryTheory.Functor.coendFlipHomPullbackObjObj` | R5, R12; no duplicate | H3 (global pullbacks: declined exact-instance weakening) | checked / 13 lines |
| `CategoryTheory.Functor.coendFlipHomPullbackObjObj_π` | R5, R12; no duplicate | H3 (global pullbacks: declined exact-instance weakening) | checked / 8 lines |
| `CategoryTheory.Functor.hasLiftingProperty_coendFlipHomPullbackObjObjπ` | R5–R6, R12; no duplicate | H3 (global pullbacks: declined exact-instance weakening) | checked / 12 lines |
| `CategoryTheory.Functor.hasLiftingProperty_coendTensor_of_levelwise` | R5–R6, R12; no duplicate | H3 (global pullbacks: declined exact-instance weakening) | checked / 11 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.flip` | R7, R12–R13; no duplicate | H4 (declined for class/instance weakenings) | checked / 19 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.isLeftQuillen_obj` | R14, initial log; no duplicate | H6 (existing API, no new hypotheses) | checked / 18 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.isLeftQuillen_flip_obj` | R14, initial log; no duplicate | H6 (existing API, no new hypotheses) | checked / 19 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.brown_hypotheses` | R14, initial log; no duplicate | H6 (existing API, no new hypotheses) | checked / 23 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.fibrations_pullbackObjObjπ` | R7, R12–R13; no duplicate | H4 (declined for class/instance weakenings) | checked / 14 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.trivialFibrations_pullbackObjObjπ_of_trivialFibrations` | R7, R12–R13; no duplicate | H4 (declined for class/instance weakenings) | checked / 13 lines |
| `HomotopicalAlgebra.IsLeftQuillenBifunctor.trivialFibrations_pullbackObjObjπ_of_trivialCofibrations` | R7, R12–R13; no duplicate | H4 (declined for class/instance weakenings) | checked / 17 lines |
| `HomotopicalAlgebra.hasCoend_for_functorTensor` | R7–R8, initial log; no duplicate | H5 (needed to state coends) | checked / 6 lines |
| `HomotopicalAlgebra.isLeftQuillenBifunctor_coendTensor` | R7–R8, initial log; no duplicate | H4 (declined for adjunction/class weakenings) | checked / 48 lines |

## External consumers

`FiniteConsumer.lean` exercises `Fin 2`, the coend descendant, all four hom formulas, and the main theorem. `EmptyConsumer.lean` exercises `PEmpty.{1}`, `isInitialCoend`, coend hom extensionality, and the main theorem. Both use the public `Type 0` model and concrete initial/terminal adjoints, and both replay with warnings as errors.
