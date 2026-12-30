# Iterative pre-review self-review

Final head: `d809336bac9afbdbd87106fc86d6a53694952354`.
Exact base: `454fb9bf9e66b47ee768e8cc4761c5f3cf6741db`.
Starting merged head: `b9346797534075b955d8c4702af692c12af0c763`; accepted r2 parent:
`4bd98570ee98e0956e2e7b08841fe3c7a626991f`.

The current note-26 rules and all official criteria were read from the copies in `task.md`.
`review.py` was treated as a source of leads, not as a verdict. `INTERFACE.md` and
`reuse-initial.log` predate the Lean edits; small canonical structure and general gluing fragments
were compiled before migration.

## Review rounds

1. **Structural candidate (`1fe3b82f545`)** — replaced both custom data structures, introduced the
   single restriction and generalized gluing constructions, migrated recursion/assembly, and
   investigated all fifteen findings. Successful API replacements were retained; the four failed
   or longer replacements were reverted with their actual errors saved. All five well-order modules
   built, and `review-candidate-1.log` was recorded. Whole-file review then found remaining line
   length and presentation issues.
2. **Wrapping candidate (`934bbc977c1`)** — wrapped declarations without changing statements or
   proofs. `review-candidate-2.log` was recorded. The span audit found that `inr_totalCorner` was
   still 53 lines under the file-inclusive declaration measurement.
3. **Corner-proof candidate (`dd12f9dec50`)** — shortened the HEq-iff transport sequence in
   `inr_totalCorner` to 49 lines. `Factorization/Assembly.lean` and the consumer built, and
   `review-candidate-3.log` was recorded. The next proof-quality pass identified undocumented
   `change`/definitional `rfl` steps.
4. **Computation-comment candidate (`b5efe2db28b`)** — explained the first group of factorization,
   restriction, and successor computations. The complete 12-module closure built with `--wfail`;
   `review-candidate-4.log` was recorded with the exact head and base. A fresh sibling audit found
   the remaining uncommented heterogeneous component steps and excess blank lines.
5. **Final complete candidate (`d809336bac9`)** — documented all remaining definitional steps and
   normalized the extra blank lines. The same closure built, and `review-candidate-5.log` has no
   silent-unfolding or long-proof/step leads. Every whole current file and exact signature was
   rechecked against each criterion below; the candidate-5 complete diff was also checked against
   the preceding whole-file review. No unresolved mathematical, API, or proof defect remains.
6. **Evidence-only repair (same clean head)** — replaced the naïve `find(':=')` splitter with a
   nesting/comment/string-aware top-level parser, regenerated complete current/base queries, and
   enumerated 2,904 open PRs. Public diff downloads stopped on HTTP 429 after 49 new successes;
   the pre-existing #74748 diff makes a 50-PR searched corpus. No Lean source or commit changed.

After each coherent committed candidate the exact head and base were passed to `review.py`.
Rejected experiments were not allowed to accumulate as compatibility wrappers. The final evidence
was regenerated after the last source edit. Later changes were external report/signature formatting,
two long-line-only edits to external native checker sources, and the evidence-only parser/search
repair described above.

## Criterion-by-criterion final pass

### Correctness

* **Inspected:** both final instances; every public/private statement through 154 exact elaborated
  signatures; quantifier order, canonical factorization/lift types, map directions, section
  compatibility, successor/limit recovery, and empty/nonempty cases. Compared the final statements
  with the accepted r2 statements.
* **Found:** no weakened conclusion, hidden premise, compatibility predicate, vacuous construction,
  or altered mathematical coverage. The canonical replacements preserve the same data: a midpoint,
  two factors and their triangle, or a diagonal and its two triangles.
* **Changed:** migrated to `Factorisation` and `CommSq.LiftStruct`, used one general restriction and
  one general gluing per presheaf, and removed duplicate uniqueness/pushout proofs. The final WFS
  statements and their nonempty/empty split are unchanged.
* **Verified/remains:** `ConsumerWellOrder.lean` instantiates both final results at `Fin 2` and
  `Fin 0` on `Type 0`, and separately checks canonical data, restriction, triangles, and identity/
  segment gluing. All four public axiom reports contain only `propext`, `Classical.choice`, and
  `Quot.sound`. No unresolved correctness issue remains.

### Reuse and duplication

* **Inspected:** full current Mathlib and Tau Ceti by statement as well as name, private declarations,
  dual/parallel forms, exact-base Tau Ceti, and a read-only current-open-PR diff corpus. Final evidence
  is 302 focused statement/goal/`have` searches plus six dual searches, 436 complete multiline
  expression/proof-term searches, 154 complete-statement exact-base searches plus two defining-body
  searches, and the same 154+2 queries over 50 covered open-PR diffs.
* **Found:** no direct replacement for the new interval constructions. The retained canonical APIs
  are exactly those listed in `INTERFACE.md`. Seven complete-expression Mathlib hits are generic
  `: Prop`, `(rfl)`, local identifiers, or `Category.comp_id _`; both defining predicate bodies have
  no hit. Exact-base hits are the three unchanged `NatTrans` declarations plus generic `: Prop` at
  D014/D015, whose bodies do not hit. In the covered PR corpus, 60 declarations self-hit in public
  #74748; only D014/D015 have non-self statement hits, again generic `: Prop`, with no non-self body
  hit. The old splitter truncated D148–D151 at named arguments and mislabeled 22 `where`-field
  fragments as whole proofs; both defects were repaired.
* **Changed:** adopted 11 findings in full and two in part. Rejected `subtypeSubtypeEquivSubtype`,
  `ObjectProperty.lift`/`Over.lift`, canonical-only `newCocone`, and bare-whiskered `reindex` after
  actual downstream errors or longer proofs; `REVIEW-DISPOSITIONS.md` links all four logs. Regenerated
  every complete/base/open-PR query from the fixed complete `S` statement.
* **Verified/remains:** the native audit checked 394 local declarations and 3,124 dependency modules
  with no duplicate declaration. Full enumeration found 2,904 open PRs, but HTTP 429 stopped downloads
  after 49 new diffs; adding existing #74748 gives 50 covered and 2,854 uncovered. The exact PR lists,
  failures, queries, and source-view method are in `open-pr-search-coverage.json` and
  `open-pr-diff-final.log`. Exhaustive open-PR duplication checking is therefore explicitly `declined`.

### Scope

* **Inspected:** the exact-base nine-file diff and every added helper for proximity to the Reedy
  well-order factorization/lifting result.
* **Found:** one mathematical repair topic. No GT bundle, AL section, other roadmap target,
  coordinator record, dependency/pin change, or publication artifact is present.
* **Changed:** only genuine `TauCeti/` changes were committed. Reports, signature replays, search
  evidence, and consumers remain under the designated scratch directory.
* **Remains:** the exact-base diff is +2337/−0 over nine files. No push, PR/issue/comment edit,
  external CI claim, full-library build, or full verifier was performed.

### Attribution

* **Inspected:** all module docstrings, references, comments, and proof structure after migration.
* **Found:** the final module retains Cisinski Proposition 2.3.13 and Hovey Theorem 5.1.3;
  construction modules identify Mathlib's recursion/cocone APIs and Tau Ceti's Reedy pair API.
  No additional closely copied formal source was identified by the full-text searches.
* **Changed:** no source credit was removed and no roadmap/status prose was introduced into Lean
  documentation. The canonical structure names now attribute the data to their actual Mathlib APIs.
* **Remains:** no missing required attribution found. “Target” in comments denotes categorical
  targets, not roadmap targets.

### Public interface

* **Inspected:** all 85 public and 69 private source declarations, actual importers and external
  consumers, all 20 exposure sites, and every characteristic equation.
* **Found:** `FactorizationOn` and `LiftOn` are namespaces only. Public general factorization gluing
  and its component/map API are consumable; lift recursion internals remain private. The three
  unchanged declarations in the canonical `NatTrans` file are included in the audit but are not
  counted as PR additions.
* **Changed:** removed wrapper fields and parallel global gluing declarations; supplied canonical
  restriction and glue equations; retained only computation-driven exposure. The exact 20 exposure
  reasons are listed in `INTERFACE.md`.
* **Remains:** against the base there are 82 added public and 69 private source declarations (151),
  plus the three unchanged public declarations in the 154-declaration audit. No compatibility
  structure, alias, forwarding module, or library consumer exists.

### Generality and hypotheses

* **Inspected:** every elaborated top-level argument group, including implicit/explicit/inherited
  instances and hypotheses that Lean prints as bare non-dependent arrows. Considered preorder/
  partial-order weakening rather than assuming it was valid.
* **Found:** generic restriction works for arbitrary functors between the displayed preorder/category
  structures; generic gluing needs no recursion, colimit, pushout, or factorization instance.
  Recursion-specific assumptions stay at their actual uses.
* **Changed:** generalized both gluing constructions over `F : K ⥤ J` and sections of
  `F.op ⋙ presheaf`; no hidden model-structure, nonempty, HEq, or transport premise was introduced.
* **Remains:** Q3 is `declined` for all 154 declarations and enumerates 1,628 argument groups,
  including 517 instance binders. It does not claim unchecked counterexamples. The final
  factorization empty-class counterexample is recorded separately in `QUALITY.md`.

### Placement and imports

* **Inspected:** every final path, namespace, import, and actual direct importer across all 104,558
  Tau Ceti source files.
* **Found:** pure order API is in `Interval.lean`, latching comparisons in `Latching.lean`, and general
  heterogeneous natural-transformation extensionality in the existing `CategoryTheory/NatTrans.lean`.
  Canonical structures use their canonical namespaces where dot notation requires them.
* **Changed:** no new file or special-to-basic import was added. The three `NatTrans` imports are
  proof-only. Recomputed direct importers include `KanExtension/Stage/Recovery/Basic`,
  `ObjectProperty/Equifier`, and `Shift/CommShift/Two` in addition to the changed modules.
* **Verified/remains:** all nine changed modules and all three external direct importers were built
  with `--wfail`. Exact-base scoped lint confirms local imports and headers; no stale compatibility
  path or redundant import remains.

### Naming

* **Inspected:** every public name against its left-hand side and conclusion, dot notation, adjacent
  names, and the official naming guide.
* **Found:** canonical fields use `mid`, `ι`, `π`, and `ι_π`; restriction and glue equations follow
  their projections (`restrict_mid_obj`, `glue_ι_app`, `extend_l_app_of_lt`). No misleading `_iff`,
  `_eq`, `_apply`, `inst…`, or compatibility name was introduced.
* **Changed:** migrated custom `Z`/`i`/`p` projections and parallel gluing names to the canonical API;
  retained `FactorizationOn`/`LiftOn` only as namespaces for interval operations.
* **Remains:** scoped lint reports zero new dot-notation findings and the native audit reports no
  duplicate declarations.

### Documentation

* **Inspected:** every module and public declaration docstring, all review-script comment leads, and
  every `change`, `rfl`, `show`, and definitional `exact` flagged during sibling audits.
* **Found:** no undocumented public declaration. Module docstrings describe the general construction,
  empty-order coverage, and references without promising a model structure.
* **Changed:** candidates 4–5 added specific computation explanations for all remaining silent-unfolding
  leads and normalized excess blank lines. Public docs describe data and equations, not proof scripts.
* **Remains:** the final silent-unfolding section is empty. “Target” comments are mathematical; no
  roadmap label or process comment was added to the Lean sources.

### Proofs and proof quality

* **Inspected:** every long declaration, nested `have`, HEq transport sequence, repeated block, and
  rejected-reuse error rather than only the lines named in the primary review.
* **Found:** the direct explicit `iicTopIioEquiv`, latching functor, `newCocone`, and `reindex` are
  shorter/more computational than the failed replacements. The retained `targetCocone` reuse is
  independent and successful. Remaining repeated-block leads are a shared corner-leg statement,
  dual append directions with shared order analysis, and routine extensionality.
* **Changed:** shortened `inr_totalCorner` from 53 to 49 lines, used `Arrow.functor_ext`, canonical
  pushout comparison, and `eq_relativeLatchingMap`, and removed the `hfun` round trip. No failed
  replacement was forced by adding hidden hypotheses or transport chains.
* **Verified/remains:** `declaration-spans-final.log` covers 154 declarations with maximum 49;
  `review-final.log` has no long proof or long `have`/`let` lead. All nine sources and 15 remaining
  external Lean files are at most 100 characters and pass warning-fatal replay (the two native
  checkers use `--run`). No `sorry`, `native_decide`, new axiom, `set_option`, or `nolint` occurs in
  executable code in those files.

### Quality pass

* **Inspected:** all 154 declarations with fresh Q1–Q5, exact public/private signatures, source spans,
  complete search text, exact-base/open-PR evidence, and final verification logs. Rechecked D060,
  D143, and D148–D151 against their source statements rather than trusting generated query text.
* **Found:** the inherited binder parser missed hypotheses that Lean prints as bare top-level arrows;
  that earlier repair remains in place. The later evidence audit found naïve top-level proof-delimiter
  splitting, non-uniform base/PR fragment selection, and own-PR-only diff coverage. These were
  evidence-generation defects, not Lean-source defects.
* **Changed:** regenerated the complete declaration inventory, 302 focused searches, 436 complete
  searches, complete-statement exact-base/open-PR searches, all 154 signatures, and Q1–Q5 after the
  last proof edit. `QUALITY.md` contains 154 entries for each of Q1, Q2, Q3, Q4, and Q5, with
  D148–D151 non-truncation assertions and 1,628 argument groups/517 instance binders unchanged.
* **Remains:** no complete-pass Lean defect remains. Exhaustive open-PR coverage is declined because
  GitHub returned HTTP 429 with no `Retry-After`; 50 of 2,904 enumerated diffs are covered. `REPORT.md`
  records exact commands, counts, hashes, direct importers, evidence boundaries, and checks not run.

## Coordinator addendum — open Q3/Q4 report items (not Lean defects)

The exact clean head `d809336bac9afbdbd87106fc86d6a53694952354` is accepted under the
Lean-only acceptance criterion: the independent build, warning-fatal replays, scoped lint, axiom
checks, module-system checks, and all fifteen reuse dispositions pass. The following declaration
entries have incomplete Q3/Q4 argument inventories. They remain **open report-only items** for the
pull-request quality-pass text and are not grounds for rejecting the Lean head:

1. **D002** — `CategoryTheory.NatTrans.heq_of_heq_app`: separately enumerate `α`, `β`, and the
   componentwise heterogeneous-equality premise; the nested-`∀` parser currently combines them.
2. **D004** — `TauCeti.stageNaturalOfCommonPresentations`: add `{i j : I}`, `V`, `W`, and `f`.
3. **D039** — `CategoryTheory.MorphismProperty.WellOrder.FromLast.naturality`: add `i₁ i₂`, `f`,
   and `hi₂`.
4. **D041** — `CategoryTheory.MorphismProperty.WellOrder.ToLast.naturality`: add `i₁ i₂`, `f`,
   and `hi₂`.
5. **D050** — `CategoryTheory.MorphismProperty.WellOrder.restrictedSquare`: add `(s : Set J)`.
6. **D072** — `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft`:
   add `[WellFoundedLT J]`.
7. **D083** —
   `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft_nonempty`:
   add `[OrderBot J]`, `[SuccOrder J]`, and `[WellFoundedLT J]`.
8. **D084** —
   `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_relativeLatchingMap`:
   add `(j : J)`.

Independent elaborated-signature parsing gives **1,646 top-level argument groups**, including
**521 instance groups**, rather than the report's **1,628 / 517**. `QUALITY.md`,
`verification-summary.json`, and the offline validator preserve the older counts and must be
corrected when the PR text is completed. This is explicitly an open documentation/quality-pass
issue, not a change to the accepted mathematical statements or proofs.

Exhaustive open-PR duplication coverage is separately `declined`: 50 of 2,904 enumerated PR diffs
were searched before HTTP 429 stopped downloads without `Retry-After`. No exhaustive claim is made.
