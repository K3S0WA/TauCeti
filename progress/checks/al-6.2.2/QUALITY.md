# Quality pass — AL §6.2.2

Exact head: `247190b03c31ef33412ab71252c9de30ed0b8ce6`.
Exact base: `34e02c832473d151d8d482d1b3f988cbabc08856`.

Quality pass:
- Q1 Mathlib duplicates: **checked** — pinned Mathlib was searched for the principal new names.
  The proof consumes the existing `ObjectProperty` lattice/full-subcategory API,
  `IsClosedUnderCardinalFilteredColimits`, inverse-image closure, accessible-preimage theorem,
  categorical-pullback-backed equivalence, and sharply-larger-cardinal existence theorem. The
  componentwise full-subcategory equivalence and small-family intersection theorem are new.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — upstream
  `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212` has no occurrences of the principal new names. The
  preflight records the 2026-12-27 open-PR search with no competing implementation. The exact diff
  adds only the canonical new module and does not duplicate the accepted preimage implementation.
- Q3 Hypotheses: **checked** — every declaration is audited below. Counterexamples are supplied
  where useful and otherwise the line explicitly says `declined` with the reason. Repleteness is
  derived from the closure witnesses, not silently omitted.
- Q4 Section variables: **checked** — the main statement has independent `w`, `v`, `u`, and `t`;
  `ι` and `[Small.{w} ι]` are explicit, all component quantifiers remain explicit, and no chosen
  cardinal leaks into the existential conclusions. The named instantiation uses a large category
  in the usual universe, `Type 0`, with a two-component family and a `PUnit` witness.
- Q5 Proofs of at most 50 lines: **checked** — the actual checker reports 14 declarations and
  maximum span 33. Source and consumer pass the actual long-line checker. The new file has 203
  lines, with +203/−0 overall, no anonymous example, `sorry`, new axiom, `native_decide`, or
  `set_option`, and no library Consumer/Checks/Examples file.

## Declaration-by-declaration Q1–Q5

For Q1/Q2, `new` means no exact or mathematical duplicate was found in the respective pinned or
upstream search. Q5 spans are the actual source spans from the checker.

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `pi` | new componentwise predicate | new | n/a — only the category and explicit index are needed | independent index universe | span 3 |
| `prop_pi_iff` | uses the defining predicate directly | new | n/a — no added premise | no section-variable leakage | span 4 |
| `toPiFullSubcategory` | canonical existing full-subcategory morphisms | new | n/a — no added premise | component index remains explicit | span 6 |
| `ofPiFullSubcategory` | canonical existing full-subcategory morphisms | new | n/a — no added premise | component index remains explicit | span 6 |
| `piFullSubcategoryEquivalence` | new equivalence, built from existing structures | new | n/a — both directions and coherence are proved without extra hypotheses | independent category/index universes | span 12 |
| `iInf_eq_inverseImage_pi` | exact lattice/diagonal characterization | new | n/a — no added premise; the exact object predicate is proved | arbitrary explicit small-or-large index at this helper level | span 6 |
| private `isClosedUnderCardinalFilteredColimits_of_le` | same standard filteredness argument as the accepted preimage API | private helper, no public duplicate | **declined** for dropping `κ ≤ κ'`: no counterexample satisfying the other premises was constructed; the order is exactly what converts a `κ'`-filtered index to a `κ`-filtered one | both cardinals share the explicit accessibility universe | span 8 |
| private `isClosedUnderCardinalFilteredColimits_pi` | componentwise use of existing closure and product-colimit APIs | private helper, no public duplicate | **declined** for dropping ambient filtered-colimit existence or a component closure instance: no counterexample satisfying all other premises was constructed; the proof uses the former for chosen component colimits and the latter at every coordinate | cardinal and index universes explicit | span 15 |
| private `exists_common_cardinal` | uses `Cardinal.SharplyLT.exists_of_small` rather than a new cardinal construction | private helper, no public duplicate | **declined** for smallness, ambient/component accessibility, and the closure family: each is used to produce one of the returned uniform witnesses; no counterexamples satisfying all other premises were constructed | small index and all witnesses use universe `w` | span 27 |
| `isAccessibleCategory_iInf_and_isClosedUnderCardinalFilteredColimits` | new small-family theorem consuming the accepted preimage theorem | new | **declined** for `[Small.{w} ι]`: it yields both the common sharply larger cardinal and `HasCardinalLT ι κ`; no large-family counterexample satisfying all other premises was constructed. **declined** for ambient accessibility: it supplies the common filtered-colimit structure; no counterexample was constructed. **declined** for component accessibility: product accessibility uses every component instance; no counterexample was constructed. **declined** for the closure family: it supplies accessible embedding and repleteness; no counterexample satisfying all other premises was constructed | full arbitrary small-family statement, no binary restriction or residual cardinal | span 33 |
| `typeTopFamily` | concrete instantiation only | new | n/a — no hypotheses | `Type 0`, explicit `Fin 2` index | span 3 |
| `typeTopFamily_iInf_iff` | exact specialization of the infimum predicate | new | n/a — no hypotheses; the predicate is `∀ _ : Fin 2, True` | no universe ambiguity | span 5 |
| `typeTopIntersectionObject` | concrete non-vacuity witness | new | n/a — no hypotheses; `PUnit` proves membership | underlying object is definitionally `PUnit` | span 4 |
| `typeTopIntersection_accessible_and_closed` | concrete application of the general theorem | new | n/a — no external hypotheses; top accessibility follows from `topEquivalence` and top closure is constructed directly | actual `Type 0` application and existential accessible embedding | span 18 |

The ordinary consumer independently checks `typeTopIntersectionObject.obj = PUnit`, the exact
membership proof, the diagonal-predicate equivalence, and the final accessibility/closure
conjunction. All 11 principal and 3 consumer axiom reports are standard-only, and native
LocalAxioms reports 27 declarations with zero violations.
