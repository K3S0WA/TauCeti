# Quality pass — MC §6.2.2

Current candidate: `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`.
Scope: all 39 declarations added or moved by the combined diff, including local instances.

- Q1 Mathlib duplicates: **checked** — every row has an actual key-statement search in
  `reuse-round2.log`; the full pinned Mathlib and Tau Ceti trees were searched, including private
  declarations. Existing constructions are reused rather than renamed: `constLimAdj`,
  `Quillen.totalRightDerived`, `Adjunction.derived`, both standard resolutions,
  `Localization.isoOfHom`, and the generic left/right derived criteria. No direct replacement for
  a new declaration was found.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — the same full-text searches cover
  the accepted base and current Tau Ceti. `reuse-open-prs.log` records three focused GitHub searches
  with zero open-PR matches; the broader initial scan found #70397, whose files supply the already
  reused homotopy-colimit development, not the new derived-limit results.
- Q3 Hypotheses: **declined** — every declaration is dispositioned below. Structural data needed to
  state a declaration is identified, and every remaining premise whose removal was not justified by
  a compiled counterexample is explicitly `declined`; no blanket minimality claim is made.
- Q4 Section variables: **checked** — warning-as-error builds include the unused-argument linters.
  The explicit signature audit found no accidental section variables. It did find and remove two
  local model-structure aliases from public types; the final types use the canonical accessible
  structures directly.
- Q5 Proofs of at most 50 lines: **checked** — `declaration-spans.log` covers all 39 declarations;
  the maximum changed-declaration span is 35 lines and none exceeds 50.

The table is declaration-specific. Q1 and Q2 refer to the named section of `reuse-round2.log`;
`reuse-open-prs.log` is the common focused open-PR evidence. Q5 spans are recomputed from the
combined base-to-candidate diff, not copied from the review script.

## `TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `isQuillen_colimConstAdj_accessibleProjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility is needed to select the named diagram model structure; no weaker-structure alternative was compiled. There are no further proof-only premises. | checked — no unused or accidental binder in the final signature/build. | checked — span 22 ≤ 50. |
| `pResolutionObj_trivialFibration_accessibleProjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility is needed to select the diagram model structure; no alternative replacement argument was compiled. There are no additional proof-only premises. | checked — no unused or accidental binder in the final signature/build. | checked — span 13 ≤ 50. |
| `isHomotopyColimitCocone_colimitCocone_of_isCofibrant_accessibleProjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility and the cofibrancy/fibrancy premise were retained without a compiled counterexample for dropping the latter. The localizations and diagram are needed to state the result. | checked — no unused or accidental binder in the final signature/build. | checked — span 24 ≤ 50. |
| `isQuillen_constLimAdj_accessibleInjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility is needed to select the named diagram model structure; no weaker-structure alternative was compiled. There are no further proof-only premises. | checked — no unused or accidental binder in the final signature/build. | checked — span 22 ≤ 50. |
| `iResolutionObj_trivialCofibration_accessibleInjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility is needed to select the diagram model structure; no alternative replacement argument was compiled. There are no additional proof-only premises. | checked — no unused or accidental binder in the final signature/build. | checked — span 13 ≤ 50. |
| `isHomotopyLimitCone_limitCone_of_isFibrant_accessibleInjectiveModelCategory` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — accessibility and the cofibrancy/fibrancy premise were retained without a compiled counterexample for dropping the latter. The localizations and diagram are needed to state the result. | checked — no unused or accidental binder in the final signature/build. | checked — span 27 ≤ 50. |

## `TauCeti/AlgebraicTopology/ModelCategory/DerivedAdjunction.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `isLocalization_diagram_of_levelwise` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` was retained without a counterexample for an arbitrary diagram model structure; the model structure and levelwise localization are needed to state the transport. | checked — no unused or accidental binder in the final signature/build. | checked — span 12 ≤ 50. |

## `TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `isIso_derivedColimitCounit_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without a counterexample; the generic cofibrant/fibrant derived criterion supplies the required invertibility. | checked — no unused or accidental binder in the final signature/build. | checked — span 11 ≤ 50. |
| `derivedColimitResolutionIso` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 15 ≤ 50. |
| `derivedColimitResolutionIso_hom` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 15 ≤ 50. |

## `TauCeti/AlgebraicTopology/ModelCategory/DerivedLimits.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `isRightQuillenLim` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — the Quillen instance is used by the derived construction; no non-Quillen counterexample was compiled. All other class binders are needed to state it. | checked — no unused or accidental binder in the final signature/build. | checked — span 4 ≤ 50. |
| `isLeftQuillenConst` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — the Quillen instance is used by the derived construction; no non-Quillen counterexample was compiled. All other class binders are needed to state it. | checked — no unused or accidental binder in the final signature/build. | checked — span 5 ≤ 50. |
| `derivedLimit` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 7 ≤ 50. |
| `derivedLimitUnit` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 8 ≤ 50. |
| `derivedLimit_isRightDerivedFunctor` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 11 ≤ 50. |
| `homotopyConstLeftDerived` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — there is no `hW` or Quillen premise; the morphism property and two localizations are exactly the data needed to state left derivability of `Ho(const)`. | checked — no unused or accidental binder in the final signature/build. | checked — span 6 ≤ 50. |
| `homotopyConstCompLeftDerived` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 14 ≤ 50. |
| `derivedLimitAdjunction` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 29 ≤ 50. |
| `derivedLimitAdjunction_counit_compatibility` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 30 ≤ 50. |
| `isIso_derivedLimitUnit_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without a counterexample; the generic cofibrant/fibrant derived criterion supplies the required invertibility. | checked — no unused or accidental binder in the final signature/build. | checked — span 12 ≤ 50. |
| `derivedLimitResolutionIso` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 15 ≤ 50. |
| `derivedLimitResolutionIso_hom` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 10 ≤ 50. |
| `derivedLimitComparison_postcompose` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 14 ≤ 50. |
| `isHomotopyLimitCone_iff_weakEquivalence_limit_lift_comp_limMap` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW`, the Quillen instance, `hτ` and `hF'` were retained without separate counterexamples. The diagram map and cone are needed to state the criterion. | checked — no unused or accidental binder in the final signature/build. | checked — span 35 ≤ 50. |
| `weakEquivalence_limit_lift_comp_limMap_fibrant_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW`, the Quillen instance and the homotopy-limit premise were retained without separate counterexamples. The cone is needed to state the conclusion. | checked — no unused or accidental binder in the final signature/build. | checked — span 11 ≤ 50. |
| `isHomotopyLimitCone_iff_forall_fibrant_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 18 ≤ 50. |
| `isHomotopyLimitCone_iff_exists_fibrant_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 18 ≤ 50. |
| `exists_fibrant_resolution_iff_forall_fibrant_resolution` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 14 ≤ 50. |

## `TauCeti/CategoryTheory/Localization/HomotopyColimits.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `homotopyLimitConeπ_eq` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — every category, localization, diagram, cone and map binder occurs in the displayed equation; there is no additional mathematical premise. | checked — no unused or accidental binder in the final signature/build. | checked — span 5 ≤ 50. |
| `homotopyLimitMap_eq` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — every category, localization, diagram, cone and map binder occurs in the displayed equation; there is no additional mathematical premise. | checked — no unused or accidental binder in the final signature/build. | checked — span 7 ≤ 50. |
| `IsHomotopyLimitCone.bijective` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — the universal-property argument is exactly the introduction/elimination datum; all other binders are needed to state it. | checked — no unused or accidental binder in the final signature/build. | checked — span 6 ≤ 50. |
| `IsHomotopyLimitCone.of_bijective` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — the universal-property argument is exactly the introduction/elimination datum; all other binders are needed to state it. | checked — no unused or accidental binder in the final signature/build. | checked — span 6 ≤ 50. |

## `TauCeti/CategoryTheory/Localization/HomotopyDerivedLimits.lean`

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `derivedLimitComparison` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — `hW` and the Quillen instance were retained without separate counterexamples. The index/base model structures, shape (co)limits and localizations are needed to state the derived construction. | checked — no unused or accidental binder in the final signature/build. | checked — span 5 ≤ 50. |
| `derivedLimitComparison_eq` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — every category, localization, diagram, cone and map binder occurs in the displayed equation; there is no additional mathematical premise. | checked — no unused or accidental binder in the final signature/build. | checked — span 6 ≤ 50. |
| `constLimAdj_const_map_lift_comp_counit` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | checked — every category, localization, diagram, cone and map binder occurs in the displayed equation; there is no additional mathematical premise. | checked — no unused or accidental binder in the final signature/build. | checked — span 17 ≤ 50. |
| `homEquiv_derivedLimitComparison` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — no counterexample was compiled for removing the derived adjunction or counit-compatibility premise. The remaining binders occur in the statement. | checked — no unused or accidental binder in the final signature/build. | checked — span 14 ≤ 50. |
| `homEquiv_homotopyLimitMap` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — no counterexample was compiled for removing the derived adjunction or counit-compatibility premise. The remaining binders occur in the statement. | checked — no unused or accidental binder in the final signature/build. | checked — span 9 ≤ 50. |
| `bijective_comp_derivedLimitComparison_iff` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — no counterexample was compiled for removing the derived adjunction or counit-compatibility premise. The remaining binders occur in the statement. | checked — no unused or accidental binder in the final signature/build. | checked — span 13 ≤ 50. |
| `isHomotopyLimitCone_iff_isIso_derivedLimitComparison` | checked — full-text key-expression and proof-route search; no direct replacement. | checked — base/current-tree search and focused open-PR search; no duplicate found. | declined — the right-derived instance and counit compatibility were retained without a counterexample for weakening them; the cone and localizations are needed to state the criterion. | checked — no unused or accidental binder in the final signature/build. | checked — span 15 ≤ 50. |

## Proof-step reuse coverage

`reuse-round2.log` additionally records searches for all nontrivial proof-step families: both
absolute derived-composition theorems, `derivedη_fac_app`/`derivedε_fac_app`, comparison naturality,
left/right iso-composition cancellation, localization inversion and `isoOfHom`, fibrant/cofibrant
derived criteria, cone universal equations, derived-adjunction Hom equivalence, saturation, and
identity weak equivalences. No proof longer than five lines has an unsearched `have` family. The
repeated four-line blocks in the review script are variable declarations and the two necessary
absolute-composition installations, not duplicated mathematical lemmas.

The two declarations removed during the API repair still appear in the historical round-2 search
log. They are not part of the final 39-declaration scope; their aliases no longer exist.

## Round-4 documentation-only amendment

`42bc9abaeb9` adds the required mathematical references to the two new dual modules. No declaration
statement, proof, instance, import, or public signature changed in that amendment, so the 39-row
Q1–Q5 audit and span inventory remain the declaration audit for the final candidate. The final
warning-as-error source replays, exact-base lint, native axiom check, public axiom check, and
external consumer were rerun afterward.
