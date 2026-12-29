# MC §6.2.1 iterative self-review

## Review protocol

The fixed base is `192d32d83f4f4f8f277da7689f77b3594f26e603`. The base wiring run is
`review-initial.log`; it has an intentionally empty `## Files` inventory and is not candidate
evidence. Candidate reviews use `review.py <actual-SHA> <fixed-base>`. Every criterion below was
applied to the whole of `AccessibleDiagram.lean`, in the required order, not merely to the diff.
Script leads are recorded separately from manual verdicts in `REVIEW-DISPOSITIONS.md`.

## Round 1 — candidate `8111ce376f0118f5b95c0583529f339653a5259b`

`review-round1-candidate-8111ce376f0118f5b95c0583529f339653a5259b.log` has the expected nonempty
inventory: one modified module, four new public declarations, and no new private declaration.

1. **Correctness.** Inspected both orientations, all eight class-preservation fields, the two
   independent index universes, and all hypotheses. Projective results use the right-Quillen
   criterion; injective results use the left-Quillen criterion. Kan source/target categories and
   base-postcomposition left/right functors are correct. No unresolved mathematical defect.
2. **Reuse.** Compared the file with `reuse-initial.log` and the declaration-specific
   `reuse-round1.log`. The proofs use the existing Kan adjunctions, `Adjunction.whiskerRight`,
   current Quillen criteria, class equations, and component simp lemmas. No direct replacement or
   duplicate helper was found.
3. **Scope.** One file and one topic, exactly §6.2.1. The only import is the canonical whiskering
   adjunction module needed by the public statements. No §6.2.2 material or unrelated refactor.
4. **Attribution.** HTT Proposition A.2.8.7 and Remark A.2.8.6 are credited, alongside the existing
   sources and the componentwise `Projective/Diagram.lean` model. No unattributed formal source.
5. **Public interface.** All four results are explicit about source and target model structures;
   no global instance chooses a structure. The new public import is required by
   `adj.whiskerRight D`. The external consumer exercises every result.
6. **Generality.** `D` and `D'` have independent levels. The accessibility and Kan-existence
   arguments are exactly those needed by the fixed constructions. Base postcomposition needs only
   the target construction's accessibility on `M'` and the base Quillen premise.
7. **Placement.** All declarations depend on the accessible structures and belong in the fixed
   file. No general private scaffolding or sibling module was introduced. No direct importer exists
   at this revision.
8. **Naming.** Names describe `(f.lanAdjunction M).IsQuillen`,
   `(f.ranAdjunction M).IsQuillen`, and `(adj.whiskerRight D).IsQuillen` with the appropriate
   structure. No name overstates an implication or duplicates a located declaration.
9. **Documentation.** **Defect found.** The new module prose and the two Kan docstrings did not
   state the relevant Kan-existence hypotheses, so they could be read as unconditional. The two
   postcomposition docstrings were also less explicit about smallness/accessibility than the
   statements. This is a documentation issue, not a statement/proof issue.
10. **Proof quality.** Each proof is short, uses named class equations and component lemmas, and
    has no `change`, `show`, undocumented `rfl`, or long intermediate `have`. The declaration-span
    maximum is 35. The repeated two-field shape is routine and does not justify another public
    helper.
11. **Quality pass.** Q1/Q2 were rerun declaration by declaration in `reuse-round1.log`. Q3/Q4 are
    recorded per declaration in `QUALITY.md`. Spans are 28, 35, 28, and 30; all lines are at most
    100 characters. The candidate build, warning-fatal source replay, consumer, exact-base lint,
    native LocalAxioms (58 declarations, zero violations), module-system check, public axioms,
    long-line checks, and diff check all pass. The quality review found the documentation omission
    above; the docstrings were not treated as sufficient merely because the linter passed.

### Round 1 repair

The module prose now says that the Kan results require the relevant Kan extensions. Both Kan
docstrings name the exact existence hypothesis and adjunction; both postcomposition docstrings
name the small index category and accessible bases. No Lean statement or proof changed. A complete
second round is required rather than accepting the repair locally.

## Round 2 — candidate `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`

`review-round2-candidate-1d7cd117db2f7731a20c5413e55cf60f9ee78f0a.log` again has exactly one
modified module and four new public results. The whole changed file was reread for each criterion
over the combined submission diff.

1. **Correctness:** rechecked every binder, universe, source/target, adjoint, and preservation
   field against the intended four statements. No defect.
2. **Reuse:** repeated Q1/Q2 for every declaration and both proof-local projections in
   `reuse-round2.log`. No replacement or duplicate; the repair introduced no new declaration.
3. **Scope:** still only the fixed module and the four §6.2.1 results plus their necessary import
   and documentation. No unrelated change.
4. **Attribution:** the HTT proposition/remark and existing formal model remain correctly cited;
   the documentation repair adds no source requirement.
5. **Public interface:** all four signatures remain explicit and are exercised externally. No
   global model-structure choice or compatibility wrapper was added.
6. **Generality:** mixed index levels, exact Kan-existence terms, and only necessary base
   accessibility/Quillen hypotheses were rechecked. No narrowing.
7. **Placement:** the fixed file remains the canonical home; no generic private material, new
   sibling, or direct importer appeared.
8. **Naming:** all four names still describe their conclusions and exact model structures; no
   duplicate or overstated suffix.
9. **Documentation:** the round 1 defect is repaired. The module now states the Kan-existence
   condition; each Kan theorem names its own condition and adjunction; both postcomposition
   docstrings name smallness and accessibility. No remaining overclaim or process text.
10. **Proof quality:** every statement and proof was rechecked line by line;
    spans are 29, 36, 29, and 30. No hidden defeq, long step, or new duplication.
11. **Quality pass:** fresh Q1–Q5 are recorded in `QUALITY.md` for every declaration. Final build,
    replays, consumer, exact-base lint, native LocalAxioms, module-system, public axioms, spans,
    character lines, and diff check pass. The four public-use script leads are justified by the
    external consumer and are not defects.

**Round 2 verdict: no unresolved defect.** The combined submission diff is ready for final
reporting; no further Lean edit is required.
