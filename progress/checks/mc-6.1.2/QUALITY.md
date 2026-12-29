# MC §6.1.2 verification and declaration-specific Q1–Q5

- **Head:** `20203270b5bd81abf6627a5193914a2763ce8ed4`
- **Base:** `b12ac514e249324253afc08fef1a8a457b76510f`
- **Committed scope:** only `TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`
- **External witness:** `DiagramConsumer.lean`, using `Type w`, finite `Discrete (ULift Bool)`, and empty `Discrete (ULift PEmpty)`.

## Quality-pass summary

- **Q1 Mathlib duplicates: checked** — name/statement searches covered every declaration below, including private helpers and the coproduct dual. Existing `rightInduced`/`leftInduced`, product accessibility, Kan adjunctions, and the product-evaluation lemma are reused; only the absent coproduct-dual computation is proved directly.
- **Q2 Tau Ceti duplicates, on main and in open PRs: checked** — source searches covered every declaration name below. Open-PR title/body searches (29 Dec 2026): `accessibleProjectiveModelCategory`, `accessibleInjectiveModelCategory`, `AccessibleDiagram`, `accessible diagram`, `projective model structure`, and `injective model structure`. Exact named-construction and file searches returned zero. The broader hits are #70398 (arrows/spans/squares), #74748 (well-order Reedy WFS), #73735 (canonical model on `Cat`), and unrelated accessible-category work; none is the general accessible projective/injective theorem. Mathlib and Tau Ceti source searches include private declarations and the dual evaluation/coproduct form.
- **Q3 Hypotheses: declined** — the per-declaration lines below distinguish definitional requirements from hypotheses retained without a counterexample. No counterexample is claimed without checking it; no generating, small-object, cofibrancy, or extra factorization hypothesis was added.
- **Q4 Section variables: checked** — warning-fatal source replay and exact-base lint report no unused-section-variable warning.
- **Q5 Proofs of at most 50 lines: checked** — 38 source declarations, maximum declaration span 14; all lines in source and consumer are at most 100 characters.

## Checks actually run

All Lean commands used the pinned `tauceti.py --repo .../verify-accessible-lifting` wrapper with `TMPDIR` in the project scratch directory; disk stayed at 49 GiB free.

- `lake build --wfail TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram`: pass, 3234 jobs.
- Warning-fatal direct source replay of `AccessibleDiagram.lean`: pass.
- Warning-fatal ordinary external consumer `DiagramConsumer.lean`: pass; it applies both constructions and all ten class equations on finite `D`, and both accessibility proofs on finite and empty `D`.
- All 14 public `#print axioms` reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms on the committed module: 42 declarations, 0 violations.
- `lake lint -- --base b12ac514e249324253afc08fef1a8a457b76510f`: pass; one changed module, 42 declarations, 13 environment linters, no findings.
- `long_lines.py`: pass. Declaration-span script: maximum 14. `git diff --check`: pass. Direct importers: none.

## Declaration-specific Q1–Q5

Q4 in every row is **checked** for the same concrete reason: the declaration is included in the warning-fatal replay and exact-base lint, with no unused-section-variable finding. Q5 spans below are taken from the final committed source, not estimated.

### `isLocallyPresentableBase`

- **Q1:** checked — The field `IsAccessibleModel.isLocallyPresentable` is used directly; no duplicate theorem.
- **Q2:** checked — searched `isLocallyPresentableBase` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** checked — only accessibility of `M` is used, via its defining local-presentability field; no `D` hypothesis occurs.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 4, at most 50.

### `modelCategoryObjectProduct`

- **Q1:** checked — The existing `piModelCategory` is installed locally; no parallel product construction.
- **Q2:** checked — searched `modelCategoryObjectProduct` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** checked — only `ModelCategory M` is required by `piModelCategory`; neither smallness of `D` nor accessibility occurs.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `isAccessibleModelObjectProduct`

- **Q1:** checked — The existing `isAccessibleModel_pi` is used directly.
- **Q2:** checked — searched `isAccessibleModelObjectProduct` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** checked — accessibility of every copy of `M` is required by `isAccessibleModel_pi`; index smallness is inferred in universe `w`, and no small-category structure on `D` is used.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `objectRestriction`

- **Q1:** checked — Searched `Functor.whiskeringLeft`, `Discrete.functor`, `piEquivalenceFunctorDiscrete`, and `Functor.pi'`; the definition is their direct composition, not a renamed duplicate.
- **Q2:** checked — searched `objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained to match the main construction. Only categorical restriction is used; no model-category or accessibility hypothesis is needed by the definition itself.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 4, at most 50.

### `objectRestrictionRightAdjunction`

- **Q1:** checked — Searched `Functor.ranAdjunction`, `Adjunction.comp`, and `Equivalence.toAdjunction`; the proof is exactly their composition.
- **Q2:** checked — searched `objectRestrictionRightAdjunction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the pointwise Kan diagrams and local presentability of `M` supplies their limits/colimits; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 6, at most 50.

### `objectRestrictionLeftAdjunction`

- **Q1:** checked — Searched `Functor.lanAdjunction`, `Adjunction.comp`, and `Equivalence.toAdjunction`; the proof is exactly their composition.
- **Q2:** checked — searched `objectRestrictionLeftAdjunction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the pointwise Kan diagrams and local presentability of `M` supplies their limits/colimits; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `isLocallyPresentableDiagram`

- **Q1:** checked — Searched Mathlib's presheaf presentability instance, `opOpEquivalence`, and `Equivalence.isLocallyPresentable`; these are composed without a new public general theorem.
- **Q2:** checked — searched `isLocallyPresentableDiagram` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` and local presentability of `M` are used by the presheaf instance and its transport across `Dᵒᵖᵒᵖ ≌ D`; no counterexample is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 6, at most 50.

### `inverseImage_fibrations_objectRestriction`

- **Q1:** checked — Searched `inverseImage`, `functorCategory`, and `fibrations_piModelCategory`; the proof is the componentwise computation.
- **Q2:** checked — searched `inverseImage_fibrations_objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained for uniformity with the main construction; no minimal-helper claim is made. `ModelCategory M` defines the displayed classes, and `IsAccessibleModel M` is explicitly omitted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `inverseImage_weakEquivalences_objectRestriction`

- **Q1:** checked — Searched `inverseImage`, `functorCategory`, and `weakEquivalences_piModelCategory`; the proof is the componentwise computation.
- **Q2:** checked — searched `inverseImage_weakEquivalences_objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained for uniformity with the main construction; no minimal-helper claim is made. `ModelCategory M` defines the displayed classes, and `IsAccessibleModel M` is explicitly omitted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `inverseImage_cofibrations_objectRestriction`

- **Q1:** checked — Searched `inverseImage`, `functorCategory`, and `cofibrations_piModelCategory`; the proof is the componentwise computation.
- **Q2:** checked — searched `inverseImage_cofibrations_objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained for uniformity with the main construction; no minimal-helper claim is made. `ModelCategory M` defines the displayed classes, and `IsAccessibleModel M` is explicitly omitted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `inverseImage_trivialFibrations_objectRestriction`

- **Q1:** checked — Searched `trivialFibrations_pi`, `inverseImage_inf`, and levelwise classes; the proof computes both components directly.
- **Q2:** checked — searched `inverseImage_trivialFibrations_objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained for uniformity with the main construction; no minimal-helper claim is made. `ModelCategory M` defines the displayed classes, and `IsAccessibleModel M` is explicitly omitted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `inverseImage_trivialCofibrations_objectRestriction`

- **Q1:** checked — Searched `trivialCofibrations_pi`, `inverseImage_inf`, and levelwise classes; the proof computes both components directly.
- **Q2:** checked — searched `inverseImage_trivialCofibrations_objectRestriction` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` is retained for uniformity with the main construction; no minimal-helper claim is made. `ModelCategory M` defines the displayed classes, and `IsAccessibleModel M` is explicitly omitted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `functorCategory_fibrations_evaluationRightAdjoint`

- **Q1:** checked — Reuses `Projective.rlp_evaluationRightAdjoint`, the existing general `T.rlp`/`Pi.map` result; no duplicate product proof.
- **Q2:** checked — searched `functorCategory_fibrations_evaluationRightAdjoint` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — local presentability supplies the products and the model WFS identifies fibrations with `(trivialCofibrations M).rlp`; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `functorCategory_cofibrations_evaluationLeftAdjoint`

- **Q1:** checked — Searched for the dual `llp_evaluationLeftAdjoint` and found none; the proof uses `Sigma.map`, `Discrete.natTrans`, and `MorphismProperty.colimMap` directly.
- **Q2:** checked — searched `functorCategory_cofibrations_evaluationLeftAdjoint` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — local presentability supplies coproducts and `isStableUnderCoproductsOfShape_cofibrations` supplies closure; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 11, at most 50.

### `projective_acyclicity`

- **Q1:** checked — Searched `rightInduced`, `evaluationAdjunctionLeft`, `hasLiftingProperty_iff`, and product lifting closure; the proof is the roadmap's componentwise right-Kan argument.
- **Q2:** checked — searched `projective_acyclicity` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — products/coproducts and the model-category lifting classes are used exactly as stated; accessibility supplies the required size of (co)limits. No counterexample without smallness or accessibility is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 13, at most 50.

### `injective_acyclicity`

- **Q1:** checked — Searched `leftInduced`, `evaluationAdjunctionRight`, `hasLiftingProperty_iff`, and coproduct lifting closure; the proof is the dual left-Kan argument.
- **Q2:** checked — searched `injective_acyclicity` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — products/coproducts and the model-category lifting classes are used exactly as stated; accessibility supplies the required size of (co)limits. No counterexample without smallness or accessibility is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 14, at most 50.

### `private instance: objectRestriction.IsRightAdjoint`

- **Q1:** checked — This only installs the existing `objectRestrictionLeftAdjunction`; no new adjunction theorem.
- **Q2:** checked — searched `private instance: objectRestriction.IsRightAdjoint` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the pointwise Kan diagrams and local presentability of `M` supplies their limits/colimits; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `private instance: objectRestriction.IsLeftAdjoint`

- **Q1:** checked — This only installs the existing `objectRestrictionRightAdjunction`; no new adjunction theorem.
- **Q2:** checked — searched `private instance: objectRestriction.IsLeftAdjoint` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the pointwise Kan diagrams and local presentability of `M` supplies their limits/colimits; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `private instance: right factorization for trivial fibrations`

- **Q1:** checked — Uses `isAccessibleWFS_rightLifted` with `IsAccessibleModel.isAccessibleWFS_cofibrations`; no parallel factorization proof.
- **Q2:** checked — searched `private instance: right factorization for trivial fibrations` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the Kan adjunction and accessibility of `M` supplies the accessible lifted factorization systems; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `private instance: right factorization for fibrations`

- **Q1:** checked — Uses `isAccessibleWFS_rightLifted` with `IsAccessibleModel.isAccessibleWFS_trivialCofibrations`; no parallel factorization proof.
- **Q2:** checked — searched `private instance: right factorization for fibrations` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the Kan adjunction and accessibility of `M` supplies the accessible lifted factorization systems; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `private instance: left factorization for cofibrations`

- **Q1:** checked — Uses `isAccessibleWFS_leftLifted` with `IsAccessibleModel.isAccessibleWFS_cofibrations`; no parallel factorization proof.
- **Q2:** checked — searched `private instance: left factorization for cofibrations` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the Kan adjunction and accessibility of `M` supplies the accessible lifted factorization systems; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `private instance: left factorization for trivial cofibrations`

- **Q1:** checked — Uses `isAccessibleWFS_leftLifted` with `IsAccessibleModel.isAccessibleWFS_trivialCofibrations`; no parallel factorization proof.
- **Q2:** checked — searched `private instance: left factorization for trivial cofibrations` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — smallness of `D` supplies the Kan adjunction and accessibility of `M` supplies the accessible lifted factorization systems; no counterexample without these hypotheses is asserted.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 11, at most 50.

### `accessibleProjectiveModelCategory`

- **Q1:** checked — Searched `ModelCategory.rightInduced` and the older `Projective.projectiveModelCategory`; this is the unrestricted accessible right-induced construction, not the cofibrantly generated special case.
- **Q2:** checked — searched `accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `accessibleProjectiveModelCategory_def`

- **Q1:** checked — A private unfolding equation for the named construction, written `:= (rfl)`; no mathematical duplicate.
- **Q2:** checked — searched `accessibleProjectiveModelCategory_def` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** checked — this is a definitional equation with no additional hypotheses.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `accessibleInjectiveModelCategory`

- **Q1:** checked — Searched `ModelCategory.leftInduced` and injective diagram constructions; no unconditional accessible injective construction was found.
- **Q2:** checked — searched `accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 3, at most 50.

### `accessibleInjectiveModelCategory_def`

- **Q1:** checked — A private unfolding equation for the named construction, written `:= (rfl)`; no mathematical duplicate.
- **Q2:** checked — searched `accessibleInjectiveModelCategory_def` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** checked — this is a definitional equation with no additional hypotheses.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 5, at most 50.

### `isAccessibleModel_accessibleProjectiveModelCategory`

- **Q1:** checked — Uses `ModelCategory.isAccessibleModel_rightInduced` directly after the named unfolding equation.
- **Q2:** checked — searched `isAccessibleModel_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `isAccessibleModel_accessibleInjectiveModelCategory`

- **Q1:** checked — Uses `ModelCategory.isAccessibleModel_leftInduced` directly after the named unfolding equation.
- **Q2:** checked — searched `isAccessibleModel_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 7, at most 50.

### `weakEquivalences_accessibleProjectiveModelCategory`

- **Q1:** checked — Uses the right-induced inverse-image definition and the private componentwise computation; no public special-case duplicate.
- **Q2:** checked — searched `weakEquivalences_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `fibrations_accessibleProjectiveModelCategory`

- **Q1:** checked — Uses the right-induced inverse-image definition and the private componentwise computation; no public special-case duplicate.
- **Q2:** checked — searched `fibrations_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `cofibrations_accessibleProjectiveModelCategory`

- **Q1:** checked — Uses the right-induced lifting class and `inverseImage_trivialFibrations_objectRestriction`.
- **Q2:** checked — searched `cofibrations_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 9, at most 50.

### `trivialCofibrations_accessibleProjectiveModelCategory`

- **Q1:** checked — Derived from `fibrations_llp` and the public projective fibration equation rather than repeating induced scaffolding.
- **Q2:** checked — searched `trivialCofibrations_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `trivialFibrations_accessibleProjectiveModelCategory`

- **Q1:** checked — Uses the definition `trivialFibrations = fibrations ⊓ weakEquivalences` and the two public levelwise equations.
- **Q2:** checked — searched `trivialFibrations_accessibleProjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 13, at most 50.

### `weakEquivalences_accessibleInjectiveModelCategory`

- **Q1:** checked — Uses the left-induced inverse-image definition and the private componentwise computation.
- **Q2:** checked — searched `weakEquivalences_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `cofibrations_accessibleInjectiveModelCategory`

- **Q1:** checked — Uses the left-induced inverse-image definition and the private componentwise computation.
- **Q2:** checked — searched `cofibrations_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.

### `fibrations_accessibleInjectiveModelCategory`

- **Q1:** checked — Uses the left-induced lifting class and `inverseImage_trivialCofibrations_objectRestriction`.
- **Q2:** checked — searched `fibrations_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 9, at most 50.

### `trivialCofibrations_accessibleInjectiveModelCategory`

- **Q1:** checked — Uses `trivialCofibrations = cofibrations ⊓ weakEquivalences` and the two public levelwise equations.
- **Q2:** checked — searched `trivialCofibrations_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 13, at most 50.

### `trivialFibrations_accessibleInjectiveModelCategory`

- **Q1:** checked — Derived from `cofibrations_rlp` and the public injective cofibration equation.
- **Q2:** checked — searched `trivialFibrations_accessibleInjectiveModelCategory` and the construction terms named in Q1 on main/private sources; the open-PR searches in the summary found no competing declaration.
- **Q3:** declined — `SmallCategory D` and `IsAccessibleModel M` are used by the Kan and accessible-factorization constructions; no counterexample without them is asserted. `ModelCategory M` is required to state the induced model structure and its classes.
- **Q4:** checked — warning-fatal replay and exact-base lint report no section-variable issue.
- **Q5:** checked — declaration span 8, at most 50.


## Addendum — official-rubric self-review

- `tools/review.py` from `claude-notes` `f83d74ab6ed6790f54a86e0766477b9959d5c9ef` was run on exact HEAD against exact base. Its initial and final outputs are byte-identical; all remaining public/private-use leads are dispositioned in `SELF-REVIEW.md`, and no silent-unfolding, exposure, repetition, long-proof, import, docstring, naming, or comment lead was reported.
- TauCetiReview `e6c4b0296319fe0e4d8a4ee01b7d415f978fd41a` was read in full: `_common.md`, all eleven angle rubrics, and the naming guide. The whole changed file received one manual pass per criterion; no source repair was needed.
- Fresh Q2 public GitHub Search API checks for open PRs containing `accessibleProjectiveModelCategory`, `accessibleInjectiveModelCategory`, or `AccessibleDiagram` each returned HTTP 200, `total_count = 0`, and `incomplete_results = false`. See `open-pr-search.log`.
- Full-text statement and proof-step reuse searches are in `reuse-search.log`; exact base/Mathlib declaration-name searches are in `declaration-search.log`. They support the per-declaration Q1/Q2 rows above.
- No Lean source changed in this addendum, so the exact-head focused build, replay, axiom, module-system, lint, line, and span results above remain results for the same commit and source hash.
