# Direct Cat model: theorem-by-theorem quality pass

Candidate: `658f99b4253d48c947a99182914c2067e481e97c`.
Base: `798ebb9af0db5b45bb584c8c438ef6dbe52c8d3a`.
Scope: exactly `Cat.lean` (+952) and `CatConsumer.lean` (+90).

checked Q1 — searched all 100 named declarations against pinned Mathlib and the rest of Tau Ceti;
generic name hits are unrelated constructions in other namespaces. Targeted statement/API searches found
no duplicate of the model, lifting, retract, factorization, bifibrancy or properness results.

checked Q2 — the prepared direct base contains none of these declarations. The ordinary-import consumer
is an intentional test harness. The cross-head generator copy of
`isIsofibration_and_isEquivalence_iff` is explicitly left to the assigned generator dedup direction;
this report does not claim integrated one-proof deduplication.

checked Q3 — every public mathematical premise has a counterexample below. The private retract helper
was strengthened by removing an unnecessary `Faithful` premise. Definition-bound or proof-specific
private helper premises without a separate minimal counterexample are explicitly `declined D`, not
silently counted as checked or asserted to be logically necessary.

checked Q4 — audited both explicit variable sections. Every section variable is used; there are no
hidden section hypotheses in the public class equalities, model instance, bifibrancy or properness API.
The consumer introduces only its universe and explicit functor/class arguments.

changed Q5 — wrapped the two overlong declarations. All 92 `Cat` declarations have span at most 42 and
all 14 consumer declarations have span at most 6; the actual long-lines tool is clean.

## Counterexamples for Q3

The discrete category on two objects is `2`; the indiscrete (contractible groupoid) category on two
objects is `I₂`; `1` is terminal and `∅` is initial. Each example retains every other premise of the
relevant statement.

* **C1.** For `obj_surjective_of_isEquivalence`, dropping equivalence but keeping isofibration: the
  inclusion `1 → 2` is an isofibration (all isomorphisms in `2` are identities) but is not surjective.
  Dropping isofibration but keeping equivalence: `1 → I₂` is an equivalence but cannot lift the
  nontrivial isomorphism, and is not surjective.
* **C2.** For strict normalization without injectivity, use the noninjective `i : 2 → 1`, `U : 2 → I₂`,
  `p : I₂ → 1`, and `V = id`; `p` is surjective, full, faithful and an isofibration, and the square
  commutes. A chosen preimage cannot equal both distinct objects supplied by `U`. For the helpers whose
  section also assumes that `i` is an equivalence, use instead the noninjective equivalence `i : I₂ → 1`
  with `U = id`, `p = i`, and `V = id`; a strict section or normalized lift again cannot cover both
  source objects. The endpoint-dependent counit and lower-triangle helper statements are not generalized
  here; see D below.
* **C3.** For `heq_of_map_heq_of_faithful`, the unique functor from the walking parallel pair to `1`
  identifies two distinct parallel arrows. Their maps are heterogeneously equal and their endpoints are
  respectively equal, but the arrows are not heterogeneously equal.
* **C4.** For lifting against a trivial fibration, dropping injectivity but keeping the trivial-fibration
  premise: in the square from C2 with `i : 2 → 1`, a lift `1 → I₂` has one object and cannot restrict to
  both distinct objects of `U`. Dropping the equivalence part of the right premise while retaining
  injectivity and isofibration: `i = p = (∅ → 1)`, `U = id∅`, `V = id1` has no lift `1 → ∅`.
* **C5.** Identity retracts give the retract-helper counterexamples. The unique functor from the walking
  parallel pair to `1` is not faithful; `∅ → 1` is not essentially surjective; `2 → 1` is not full; and
  `1 → I₂` is not an isofibration. Fullness alone is sufficient for `full_of_retract`, so its former
  faithful premise was removed rather than justified by a spurious counterexample.
* **C6.** For trivial-cofibration lifting, dropping only injectivity: `i : I₂ → 1` is an equivalence,
  `p = i`, `U = V = id`, and no lift can be a strict section on objects. Dropping only equivalence:
  `i = p = (∅ → 1)` preserves injectivity and isofibration but has no lift. Dropping only isofibration:
  `i = p = (1 → I₂)` is an injective-on-objects equivalence, with `U = id1`, `V = idI₂`; a lift would
  make the constant composite `p ∘ L` equal the identity on `I₂`.
* **C7.** The two consumer lifting theorems use the canonical class equalities, so C4 and C6 respectively
  discharge their `Cofibration`, `WeakEquivalence` and `Fibration` premises with the same examples.
* **D.** `liftObj_eq`, `trivialFibrationLift_comp`, `inverseObjIso_inclusion`, `rezkIso_hom`,
  `rezkObj_over`, and `rezkLiftFunctor_comp` are private implementation specifications. Their
  surjectivity/full/faithful/isofibration instances or earlier endpoint equalities are used to form the
  data being specified. For the injectivity-dependent endpoint and lower-triangle statements, no separate
  minimal counterexample was constructed. Every call site supplies all premises and no public
  generalization is claimed; these are explicit audit limitations, not assertions of logical necessity.

## Declaration matrix

Q1/Q2 are per declaration; consumer rows are intentional ordinary-import tests. Q5 is the actual span
from `declaration_spans.py`.


| File | Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|---|
| Cat.lean:39 | `equivalences` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:43 | `injectiveOnObjects` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:47 | `isofibrations` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:51 | `mem_equivalences_iff` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:55 | `mem_injectiveOnObjects_iff` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:59 | `mem_isofibrations_iff` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:63 | `instance equivalences.HasTwoOutOfThreeProperty` | checked | checked | n/a | checked | checked (21) |
| Cat.lean:84 | `cylinderObjects` | checked | checked | n/a | checked | checked (3) |
| Cat.lean:87 | `cylinderObjectMap` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:92 | `cylinder` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:96 | `cylinderProjection` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:100 | `cylinderInclusion` | checked | checked | n/a | checked | checked (15) |
| Cat.lean:115 | `cylinderInclusion_comp_projection` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:121 | `cylinderInclusion_obj_injective` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:126 | `cylinderProjection_obj_surjective` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:131 | `cylinderProjection_essSurj` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:137 | `cylinderProjection_full` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:143 | `cylinderProjection_faithful` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:149 | `cylinderProjection_isEquivalence` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:153 | `cylinderProjection_isIsofibration` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:159 | `cylinderFactorization` | checked | checked | n/a | checked | checked (18) |
| Cat.lean:177 | `pathObject` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:183 | `path` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:187 | `pathProjection` | checked | checked | n/a | checked | checked (16) |
| Cat.lean:203 | `pathInclusion` | checked | checked | n/a | checked | checked (7) |
| Cat.lean:210 | `pathInclusion_comp_projection` | checked | checked | n/a | checked | checked (11) |
| Cat.lean:221 | `pathInclusion_obj_injective` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:226 | `pathInclusion_full` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:231 | `pathInclusion_faithful` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:236 | `pathInclusion_essSurj` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:241 | `pathInclusion_isEquivalence` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:245 | `pathProjection_isIsofibration` | checked | checked | n/a | checked | checked (15) |
| Cat.lean:260 | `pathFactorization` | checked | checked | n/a | checked | checked (17) |
| Cat.lean:277 | `obj_surjective_of_isEquivalence` | checked | checked | checked C1 | checked | checked (10) |
| Cat.lean:287 | `isIsofibration_and_isEquivalence_iff` | checked | checked; integration dedup pending | n/a | checked | checked (16) |
| Cat.lean:303 | `instance HasFactorization (cylinder)` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:307 | `instance HasFactorization (path)` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:311 | `instance injectiveOnObjects.IsStableUnderRetracts` | checked | checked | n/a | checked | checked (23) |
| Cat.lean:334 | `liftObj` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:340 | `liftObj_eq` | checked | checked | declined D | checked | checked (11) |
| Cat.lean:351 | `liftObj_inclusion` | checked | checked | checked C2 | checked | checked (9) |
| Cat.lean:360 | `trivialFibrationLift` | checked | checked | n/a | checked | checked (15) |
| Cat.lean:375 | `trivialFibrationLift_comp` | checked | checked | declined D | checked | checked (9) |
| Cat.lean:384 | `heq_of_map_heq_of_faithful` | checked | checked | checked C3 | checked | checked (9) |
| Cat.lean:393 | `trivialFibrationLift_inclusion_comp` | checked | checked | checked C2 | checked | checked (23) |
| Cat.lean:416 | `hasLiftingProperty_of_injectiveOnObjects_of_trivialFibration` | checked | checked | checked C4 | checked | checked (20) |
| Cat.lean:436 | `faithful_of_retract` | checked | checked | checked C5 | checked | checked (19) |
| Cat.lean:455 | `essSurj_of_retract` | checked | checked | checked C5 | checked | checked (12) |
| Cat.lean:467 | `full_of_retract` | checked | checked | changed; Full checked C5 | checked | checked (42) |
| Cat.lean:509 | `instance equivalences.IsStableUnderRetracts` | checked | checked | n/a | checked | checked (10) |
| Cat.lean:519 | `isIsofibration_of_retract` | checked | checked | checked C5 | checked | checked (38) |
| Cat.lean:557 | `instance isofibrations.IsStableUnderRetracts` | checked | checked | n/a | checked | checked (13) |
| Cat.lean:570 | `inverseObj` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:575 | `inverseObjIso` | checked | checked | n/a | checked | checked (12) |
| Cat.lean:587 | `inverseObj_inclusion` | checked | checked | checked C2 | checked | checked (8) |
| Cat.lean:595 | `inverseObjIso_inclusion` | checked | checked | declined D | checked | checked (11) |
| Cat.lean:606 | `inverse` | checked | checked | n/a | checked | checked (8) |
| Cat.lean:614 | `inverse_obj_apply` | checked | checked | n/a | checked | checked (3) |
| Cat.lean:617 | `inverseCounit` | checked | checked | n/a | checked | checked (7) |
| Cat.lean:624 | `inverse_map_inclusion` | checked | checked | checked C2 | checked | checked (21) |
| Cat.lean:645 | `inverse_comp_inclusion` | checked | checked | checked C2 | checked | checked (9) |
| Cat.lean:654 | `rezkBaseIso` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:660 | `chooseIsoLiftObj` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:665 | `chooseIsoLift` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:670 | `chooseIsoLift_hom` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:676 | `rezkLift` | checked | checked | n/a | checked | checked (9) |
| Cat.lean:685 | `rezkObj` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:690 | `rezkIso` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:695 | `rezkObj_inclusion` | checked | checked | checked C2 | checked | checked (9) |
| Cat.lean:704 | `rezkIso_hom` | checked | checked | declined D | checked | checked (22) |
| Cat.lean:726 | `rezkLiftFunctor` | checked | checked | n/a | checked | checked (24) |
| Cat.lean:750 | `rezkObj_over` | checked | checked | declined D | checked | checked (9) |
| Cat.lean:759 | `rezkLiftFunctor_comp` | checked | checked | declined D | checked | checked (39) |
| Cat.lean:798 | `rezkLiftFunctor_inclusion_comp` | checked | checked | checked C2 | checked | checked (19) |
| Cat.lean:817 | `hasLiftingProperty_of_trivialCofibration` | checked | checked | checked C6 | checked | checked (23) |
| Cat.lean:840 | `categoryWithWeakEquivalencesCat` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:844 | `categoryWithCofibrationsCat` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:848 | `categoryWithFibrationsCat` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:853 | `modelCategory` | checked | checked | n/a | checked | checked (18) |
| Cat.lean:871 | `canonicalModelCategory` | checked | checked | n/a | checked | checked (3) |
| Cat.lean:874 | `weakEquivalences_modelCategory` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:878 | `cofibrations_modelCategory` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:882 | `fibrations_modelCategory` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:886 | `trivialCofibrations_modelCategory` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:891 | `trivialFibrations_modelCategory` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:896 | `isEmpty_initial` | checked | checked | n/a | checked | checked (13) |
| Cat.lean:909 | `isCofibrant` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:915 | `toPoint` | checked | checked | n/a | checked | checked (4) |
| Cat.lean:919 | `isIsofibration_toPoint` | checked | checked | n/a | checked | checked (15) |
| Cat.lean:934 | `isFibrant` | checked | checked | n/a | checked | checked (6) |
| Cat.lean:940 | `isLeftProper` | checked | checked | n/a | checked | checked (5) |
| Cat.lean:945 | `isRightProper` | checked | checked | n/a | checked | checked (8) |
| CatConsumer.lean:29 | `modelCategory_consumer` | n/a | n/a | n/a | checked | checked (3) |
| CatConsumer.lean:32 | `weakEquivalences_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:36 | `cofibrations_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:40 | `fibrations_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:44 | `trivialCofibrations_consumer` | n/a | n/a | n/a | checked | checked (6) |
| CatConsumer.lean:50 | `trivialFibrations_consumer` | n/a | n/a | n/a | checked | checked (5) |
| CatConsumer.lean:55 | `lifting_trivialCofibration_consumer` | n/a | n/a | checked C7 | checked | checked (5) |
| CatConsumer.lean:60 | `lifting_trivialFibration_consumer` | n/a | n/a | checked C7 | checked | checked (5) |
| CatConsumer.lean:65 | `factorization_trivialCofibration_consumer` | n/a | n/a | n/a | checked | checked (5) |
| CatConsumer.lean:70 | `factorization_trivialFibration_consumer` | n/a | n/a | n/a | checked | checked (5) |
| CatConsumer.lean:75 | `isCofibrant_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:79 | `isFibrant_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:83 | `isLeftProper_consumer` | n/a | n/a | n/a | checked | checked (4) |
| CatConsumer.lean:87 | `isRightProper_consumer` | n/a | n/a | n/a | checked | checked (4) |

Build, replay, lint and axiom results are recorded separately; this static quality pass does not assert them.
