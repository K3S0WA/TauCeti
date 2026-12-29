# Iterative official-rubric self-review — MC §6.2.3

Final candidate: `cfdf2e72630b81767138552d4b9a661333267a6d`.
Base: `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`.

## Review rounds actually run

- **Wiring check:** `review-initial.log`, base against base. Its output was used only to check the
  script/environment, never as candidate evidence.
- **Round 1:** `dfc27d5956a51a9c6bf8982460679c8d0f2f0b67`, `review-round1.log`.
  The inventory contained exactly `AccessibleDiagram.lean`, `DerivedKan.lean`, and
  `HomotopyKanExtensions.lean`. The full review found nine missing local-instance docstrings and
  two overlong local `have` blocks. All siblings were checked. The instances were documented and
  both structured/costructured-arrow isomorphism constructions were inlined without changing their
  statements. Those repairs were replayed individually before the next commit.
- **Round 2 / final:** `cfdf2e72630b81767138552d4b9a661333267a6d`, `review-round2.log`.
  The same nonempty three-file inventory was confirmed. Every whole changed file was reviewed
  under every criterion below. The final pass found no unresolved library defect. A separate
  external-consumer elaboration failure was repaired without changing the candidate: accessible
  right criteria take source `LD` then target `LD'`, whereas generic right localization transport
  takes `LB₁ LB₂ LA₁ LA₂`. The final consumer passes with warnings as errors.

After round two, the combined base-to-HEAD diff was rechecked, all declaration-specific Q1–Q5 rows
were regenerated, and the focused build/lint/axiom/signature/consumer checks were rerun. Script
output was treated as leads, not verdicts; every lead and its disposition is recorded in
`REVIEW-DISPOSITIONS.md`.

## Correctness

- **Inspected:** the exact target and both universal-property orientations; `CatCommSq.iso` and its
  inverse; source/candidate replacement maps; both comparison isomorphisms and uniqueness;
  localization transport; left/right derived comparisons and their source/target localizations;
  every/some/standard replacement statements; and all public signatures.
- **Found/changed:** the implementation uses `Nonempty` universal-arrow witnesses, so the
  predicates are in `Prop` while `desc`/`lift` expose the universal maps. The left comparison is
  `α.app F ≫ LB.map ((adj.homEquiv F G).symm η)`; the right comparison is
  `LA.map (adj.homEquiv G F η) ≫ β.app F`. Left derived data are on `WA`, right derived data on
  `WB`. Source and candidate invariance use the correct opposite pre/postcomposition directions.
  Generic replacement criteria use `adj.IsQuillen` and install directional instances internally.
- **Remaining:** none found. The external finite and empty-source consumers check the public
  orientations in an ordinary model. The §3.1.3 derived-functor instances remain explicit roadmap
  premises even though the Hom-bijection argument itself uses the compatible derived adjunction;
  this is disclosed in Q3 rather than hidden as a minimality claim.

## Reuse

- **Inspected:** `reuse-initial.log`, `reuse-final.log`, and `reuse-open-prs.log`, including full
  pinned-Mathlib text, accepted-base and other current Tau Ceti, private/opposite forms, 23 related
  local PR/topic refs, and two focused public PR searches.
- **Found/changed:** reused `StructuredArrow.IsUniversal`, `CostructuredArrow.IsUniversal`,
  `Localization.isoOfHom`, `Localization.uniq`, `compUniqFunctor`, `liftNatIso`, `CatCommSq.iso`,
  `Adjunction.derived`, total derived functors, `f.lanAdjunction`, `f.ranAdjunction`, levelwise
  localization, model factorization, and both standard resolutions. The final log has one
  key-statement section for each of 112 declarations and separate searches for all 83 local
  `have`/`let` steps in longer proofs. Hits are existing APIs or analogues, not silently ignored
  duplicates.
- **Remaining:** no known duplicate in the searched trees/refs. Public web results are search
  evidence, not a claim that unindexed future work cannot exist.

## Scope

- **Inspected:** every path and every declaration in the combined diff.
- **Found/changed:** the final diff is exactly +1674/−2 in three TauCeti files. It contains only
  §6.2.3 definitions, dual results, derived/replacement criteria, and their accessible instances.
  No §6.2.4 work, inserter merge, Consumer/Checks library module, dependency pin, script, lakefile,
  coordinator record, or `.github` change was introduced.
- **Remaining:** none. Consumers, signatures, module-system helpers, and reports are scratch
  artifacts only.

## Attribution

- **Inspected:** all three module docstrings and the source-oriented declaration prose.
- **Found/changed:** the new generic modules cite Cisinski and HTT after Proposition A.2.8.7 and
  Remark A.2.8.8. `AccessibleDiagram.lean` retains its accepted induced-model-structure and HTT
  references and describes the new Kan replacement results in its module overview. The structured
  arrow and derived-adjunction formal sources are named by the APIs actually reused.
- **Remaining:** no missing mathematical source was identified. No roadmap status language was
  added to library documentation.

## Public interface

- **Inspected:** every exported name/signature, all nine local instances, universal-map
  introduction/elimination, characteristic equations, transport isomorphisms/Hom equivalences,
  comparison compatibility/uniqueness, derived criteria, resolution isomorphisms and formulas.
- **Found/changed:** the predicates are propositions with public `_def` equations; `desc`/`lift`,
  `desc_spec`/`lift_spec`, and `bijective`/`of_bijective` make them usable without unfolding.
  Localization independence includes explicit transport isomorphisms and Hom-map squares. The
  ordinary restriction functor is exposed only because candidate arrows and ordinary Kan
  adjunctions must refer to its value, and the declaration docstring states that reason. Accessible
  public types use the canonical accessible structures, not proof-local model aliases.
- **Remaining:** target exports not used elsewhere on the branch are retained intentionally. The
  external consumer exercises the required API families, and `PublicSignatures.lean` elaborates all
  106 nonprivate declarations; branch-local usage is not the sole interface test.

## Generality

- **Inspected:** universe binders, arbitrary categories/localizers/localizations, arbitrary small
  diagram shapes, directional Quillen hypotheses, and accessible specializations.
- **Found/changed:** generic homotopy-Kan results are model-category independent. Generic model
  results precede the projective/injective specializations. `D` and `D'` are not terminal or equal,
  and there is no combinatorial or cofibrantly generated restriction. `Type 0`, a finite nonidentity
  index functor, and an empty source were instantiated externally. No replacement-naturality
  hypothesis appears.
- **Remaining:** Q3 is `declined` wherever a premise-weakening counterexample was not checked. In
  particular, the explicit §3.1.3 derived-functor premise is documented rather than presented as
  logically unavoidable for the helper Hom-equivalence.

## Placement and imports

- **Inspected:** module locations, all imports, and the direct-importer graph after the last import
  edit.
- **Found/changed:** `HomotopyKanExtensions.lean` sits beside the homotopy-(co)limit localization
  modules; `DerivedKan.lean` sits beside `DerivedColimits.lean` and `DerivedLimits.lean`; only the
  canonical `AccessibleDiagram.lean` received accessible instances. No `AccessibleDiagram*`
  sibling was created. The recomputed chain is `HomotopyKanExtensions → DerivedKan →
  AccessibleDiagram`, with no direct importer of `AccessibleDiagram`. The focused build covered
  all three.
- **Remaining:** no unused-import finding from the review script or exact-base scoped lint.

## Naming

- **Inspected:** all 112 names against their left-hand sides, dual names, declaration namespaces,
  and the 100-character limit.
- **Found/changed:** left/right and pre/postcomposition names follow the actual map direction;
  `_def` is used for definitional restatements and `_iff` for equivalences. Accessible additions use
  the short `_projective`/`_injective` suffixes required by the line limit. Accepted declarations
  retain their original names; the accidental global rename from an earlier draft was not kept.
- **Remaining:** no duplicate-name or dot-notation finding. Scoped lint reports zero new and zero
  ratchetable dot-notation issues.

## Documentation

- **Inspected:** module docstrings, every public declaration docstring, local-instance docstrings,
  formulas and hypotheses in prose, and blank-line/layout conventions.
- **Found/changed:** round one found nine missing local-instance docstrings; all were added. The
  final review script has no public-docstring lead. The module overviews describe both duals,
  localization independence, derived comparison and replacement criteria without promising any
  omitted naturality statement.
- **Remaining:** no scoped-lint documentation finding. Comment-word leads were ordinary uses of
  “target”, not roadmap labels or status claims.

## Proofs

- **Inspected:** every proof longer than five lines, all 83 local `have`/`let` steps, review-script
  leads for silent unfolding/repetition/exposure/long steps, and all `rfl`/`change` sites.
- **Found/changed:** the two long local arrow-isomorphism `have` blocks from round one were inlined.
  Existing universal-arrow, localization and derived-composition lemmas carry the arguments. The
  transport `change` has an explicit local-abbreviation comment. Definitional equations use `(rfl)`.
  No `sorry`, new axiom, `native_decide`, library `set_option`, numeric projection, `example`, or
  exposed-body workaround was introduced.
- **Remaining:** no proof span exceeds 34 lines and no character line exceeds 100. Repeated
  some/every blocks are required statement duals; repeated derived-adjunction blocks install the
  local absolute-composition instances needed by two separate public declarations, not duplicated
  standalone mathematical lemmas.

## Quality pass

- **Inspected:** all 112 declaration-specific Q1–Q5 rows, including six private helpers, nine local
  instances, and every mathematical/instance premise.
- **Found/changed:** fresh statement and proof-step searches were run after the final commit;
  public signatures, axiom reports, and declaration spans were regenerated. The inventory checker
  confirms 112 reuse sections, 83 step searches, 112 quality rows, 106 public signatures, and 106
  public axiom reports in matching order. Q3 explicitly says `declined` where no checked
  counterexample was supplied.
- **Remaining:** no unreported scoped check. A full-library build/verifier was intentionally not run
  under the task boundary; the exact focused evidence and non-actions are listed in `REPORT.md`.
