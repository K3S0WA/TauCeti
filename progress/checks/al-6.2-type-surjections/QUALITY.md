# Quality pass — surjections in `Arrow (Type w)`

Exact head: `8785d191edf4f08a0013d490afe57efb4d49d1f5`.
Exact base: `fb3be1611f5f317993bedb98549f4f4ad424944b`.
Changed source: only `TauCeti/CategoryTheory/Presentable/TypeSurjections.lean` (+268/-0).

Quality pass:
- Q1 Mathlib duplicates: **checked** — pinned Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0` was searched for the new names and for the RLP/surjectivity and accessibility statements. The proof reuses `isSplitEpi_iff_surjective`, `rlp_ofHoms_iff_hasLiftingProperty`, `IsCardinalPresentable.exists_commSq_of_isColimit`, `rlp_closedPresentation`, and `isAccessibleCategory_of_hasSmallFilteredGenerator`; it adds no renamed wrapper of those results.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — upstream `d89d081dfa4866acdec50b435b954df4ebe3b944` has no occurrence of the new names. Read-only GitHub open-PR searches for `typeSurjections`, `TypeSurjections`, and `emptyToPUnit` each returned zero on 2026-12-28. The preflight's broader accessible-surjections search found only unrelated TauCeti#59134. Private helpers were included in the local duplicate review.
- Q3 Hypotheses: **checked** — every declaration is audited below. The negative `PUnit ⟶ Bool` witness refutes dropping surjectivity from the presentation helper. Other retained helper premises either are needed to state the result or have explicit `declined` minimality notes; none is silently justified merely by proof use.
- Q4 Section variables: **checked** — the only global universe is `w`; there are no section-variable binders. Cardinal and presentation parameters are explicit. `Type 0` instantiations check the large-category statement in the usual universe.
- Q5 Proofs of at most 50 lines: **checked** — the actual checker reports 22 source declarations and maximum span 32. Source and consumer pass the actual long-line checker. There is no anonymous example, `sorry`, new axiom, `native_decide`, `set_option`, or library Consumer/Checks/Examples file.

## Declaration-by-declaration Q1–Q5

For Q1/Q2, `new` means no exact or mathematical duplicate was found in the respective search. Q5 spans are the actual source spans from the checker. A bare object or morphism parameter is needed to state the declaration, not an extra mathematical premise.

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `Types.emptyToPUnit` | canonical singleton generator map, no named duplicate | new | n/a — no premise | only universe `w` | span 11 |
| `typeSurjections` | literal `Function.Surjective f.hom`, no duplicate | new | n/a — exact required predicate, no premise | no hidden binder | span 4 |
| `typeSurjections_iff` | public `_iff` API for the new predicate | new | n/a — only the arrow being characterized | explicit arrow | span 5 |
| `typeSurjections_iff_isSplitEpi` | consumes Mathlib's exact equivalence | new | n/a — only the arrow being characterized | explicit arrow | span 5 |
| `typeSurjections_eq_splitEpimorphisms_objectPropertyArrow` | new equality of the exact object properties | new | n/a — no premise | no hidden binder | span 8 |
| `single_emptyToPUnit_rlp_iff_surjective` | combines existing singleton-RLP and split-epi APIs with an explicit lift | new | n/a — only the function being characterized; empty and nonempty targets are covered by choice of a right inverse | explicit source/target | span 27 |
| `typeSurjections_eq_single_emptyToPUnit_rlp_objectPropertyArrow` | new exact RLP presentation of the same full subcategory | new | n/a — no premise | no hidden binder | span 8 |
| `typeSurjections_iff_single_emptyToPUnit_rlp` | membership form of the preceding equality | new | n/a — only the arrow being characterized | explicit arrow | span 7 |
| `isClosedUnderIsomorphisms_typeSurjections` | instance from RLP repleteness, not a duplicate theorem | new | n/a — no premise | universe occurs in conclusion | span 5 |
| private `isFinitelyPresentable_left_single_emptyToPUnit` | direct finite-type presentability for the new singleton generator | new private helper | needed to state — presentability is asserted at the source of the supplied generator member | explicit member | span 7 |
| private `isFinitelyPresentable_right_single_emptyToPUnit` | direct finite-type presentability for the new singleton generator | new private helper | needed to state — presentability is asserted at the target of the supplied generator member | explicit member | span 7 |
| private `isStableUnderFilteredColimits_single_emptyToPUnit_rlp` | no existing filtered-RLP theorem found; proof factors each square through a stage | new private helper | n/a — no added premise; finite endpoint presentability is proved locally | filtered index stays local | span 32 |
| `isClosedUnderCardinalFilteredColimits_typeSurjections` | instance obtained from the exact RLP object property | new | n/a — no premise | `aleph0` explicit | span 7 |
| private `hasCardinalLT_single_emptyToPUnit_liftingSquare` | new direct bound using finite generator hom-types | new private helper | **declined** for dropping `[Fact κ.IsRegular]`: no nonregular counterexample was constructed. Dropping `[IsCardinalPresentable X κ]` is refuted by the identity on `κ.ord.ToType`: its target has cardinal `κ`, so the `PUnit`-hom lifting squares are not `< κ` | cardinal and arrow explicit | span 18 |
| private `exists_typeSurjections_presentation` | new assembly of the verified RLP refinement, with all smallness premises discharged | new private helper | **declined** for dropping regularity or `SharplyLT aleph0 κ`: no counterexample satisfying the other premises was constructed and minimality over all regular cardinals was not investigated. Dropping `hX` is refuted by `PUnit ⟶ Bool` selecting `false`: a presentation by surjections would imply surjectivity by the proved filtered closure | all premises explicit | span 30 |
| private `hasSmallFilteredGenerator_typeSurjections` | new small-generator package, not a strict-image shortcut | new private helper | n/a — no premise; essential smallness, containment, and generation are all proved | chosen cardinal remains internal | span 18 |
| `isAccessibleCategory_typeSurjections` | instance from the existing small-filtered-generator theorem | new | n/a — no premise; not inferred from split-epi algebras | exact full subcategory in conclusion | span 6 |
| `exists_isClosedUnderCardinalFilteredColimits_typeSurjections` | existential accessible-embedding conclusion at `aleph0` | new | n/a — no premise | existential regular cardinal, no leaked choice | span 6 |
| `boolToPUnit` | concrete required positive arrow | new | n/a — no premise | `Type 0` | span 4 |
| `boolToPUnit_mem_typeSurjections` | positive membership witness | new | n/a — no premise; both `PUnit` targets are covered | `Type 0` | span 6 |
| `pUnitToBool` | concrete required negative arrow | new | n/a — no premise | `Type 0` | span 4 |
| `pUnitToBool_not_mem_typeSurjections` | negative membership witness; `true` has no preimage | new | n/a — no premise | `Type 0` | span 8 |

The ordinary-import consumer independently checks the exact predicate, split-epi equivalence, repleteness, accessibility, existential filtered closure, and both witnesses. All 16 public-declaration axiom reports are standard-only, and native LocalAxioms reports 23 compiled declarations with zero violations.
