# Tau Ceti ModelCategories §4.2.3 P1b — completed

## Revision and scope

- Branch/worktree: `al/cell-subcomplex`, `verify-transfinite-projective-alt`.
- Allocated base: `cb37cf174c5ebe2e94647155fe291ba29f5b4150`.
- Final clean head: `d1690233ee61f7c1eb2d78e4fd9fd98c3a36f31a`.
- Commits: `2242abf45e2` (reindexing/cutoff) and `d1690233ee6` (filtered unions).
- Four new TauCeti files, 942 insertions and no deletions; all are below 1250 lines and the conservative maximum declaration span is 49 lines. No edits outside TauCeti are in the branch.

## Mathematical construction

`CellSubcomplex/Reindexing.lean` defines selected-cell and cutoff order embeddings and packages a generator with its attaching map, inclusion, subdiagram pushout, and original pushout in `Attachment`. `Attachment.reindex` eliminates the two endpoint equalities once and rebuilds the package, transporting both squares without `eqToHom`/`erw`/`HEq` repair. `cutoff` uses the existing `Iic` continuity and terminal cocone, with public cell/object/map/original-map/inclusion and bottom/top computation rules. `cutoffAttachment.original` preserves the original attaching square, and unselected transitions use the same packaged endpoint transport. `arrow_cutoff_mem` uses accepted flattening for actual cell membership.

`CellSubcomplex/Union.lean` defines coherent subcell morphisms (including transport of every attachment witness), their category, and generic staged colimit interchange. Under `IsFiltered α` and `HasColimitsOfSize.{wα,wα} C`, `union` computes stages and targets by colimits. Limit-prefix continuity reuses the same interchange theorem. `underSquare` packages the selected square on the final under-category; pointwise pushouts and preservation by `colim`, followed by one constant/finality square transport, prove `union_isPushout`. Original squares reduce to the witnessing member by `unionToOriginal_ι`. Unselected transitions are colimits of isomorphisms. Public cell/object/map/cocone/original/attachment computation APIs are provided, and `arrow_union_mem` again uses accepted flattening.

The ordinary-import consumers exercise empty, total, and selected cases of the nonidentity one-cell `Type` presentation, both selected pushout squares, cutoff bottom behavior, union cell sets, staged cocones, and actual cell membership. No filtered small-subcomplex exhaustion, Corollary 8.7.7, or full PGM result is asserted.

## Checks at the final content

- Named `lake build --wfail` for all four modules: PASS, 2660 jobs.
- Warning-fatal exact-source replay of every module: PASS.
- Exact-base scoped lint: PASS; 4 modules, 249 declarations, 47 documentation checks, 13 environment linters; scoped diff +942/-0.
- Native LocalAxioms: PASS, 249 declarations, 0 violations.
- Focused compiled-artifact isModule: PASS, 4/4.
- Actual TauCetiTools `long_lines.py` on all four files: PASS.
- Fifteen ordinary-import `#print axioms` checks for central generic and concrete declarations: every report is exactly `propext`, `Classical.choice`, `Quot.sound`.
- Forbidden-construct scan and `git diff --check`: PASS. Conservative declaration-span maxima: 28, 15, 49, and 12 lines.
- Disk remained at 19 GiB available at the final checks. No full verifier, push, PR, issue, or comment was performed.

An earlier combined `lake test` passed native LocalAxioms and then ran an unscoped module audit, which failed on unrelated unbuilt modules. The native phase was rerun alone with exit status 0, and the required focused isModule audit passed separately. `AxiomConsumer.lean` and `modules.txt` in this directory record the focused ordinary-import and module selections.
