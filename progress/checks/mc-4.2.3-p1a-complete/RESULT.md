# P1a cell concatenation — completed

## Exact revision and scope

- Allocated base: `b7df2ce0023e3678de90c9a6562237d8448cad82` (verified ancestor).
- Final head: `48d011f4c32854723dddfe3b00eebc538675e656` on `al/cell-concatenation-r2`.
- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-transfinite-projective-alt` (clean).
- Changes: 996 additions, 2 deletions, all under `TauCeti/`; new files are below 1250 lines and declarations are below 50 lines.

## Sources and mathematical construction

- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition/Continuity.lean`: proves raw lexicographic concatenation is well-order continuous at inner limits, outer limits, and successor block bottoms using final prefix inclusions and existing colimit APIs.
- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition/Flattening.lean`: defines the public `Index`, `functorIndex`, `functorIndex_map`, `inclIndex`, `inclIndex_app`, `isoBotIndex`, and `facIndex` APIs. Essential stages are non-bottom inner stages, the global bottom, and bottoms with cofinal non-bottom predecessors. `flattenOfShape` constructs bounded/unbounded `P.TransfiniteCompositionOfShape` presentations without a stability assumption. `mem_transfiniteCompositions_of_iterated` and `transfiniteCompositions_idem` prove flattening and idempotence under the sufficient hypothesis `[P.RespectsIso]`, not a necessity assertion.
- `TauCeti/CategoryTheory/SmallObject/CellSubcomplex.lean`: `SubcellDiagram.arrow_mem` applies generic flattening to `d.cellChain`, yielding actual `transfiniteCompositions.{w} (pushouts I) d.arrow` membership.
- `TauCeti/CategoryTheory/SmallObject/CellSubcomplex/Flattening.lean`: ordinary-import generic and selected-cell consumers on the total diagram of the existing one-cell `Type` witness, whose original `Shrink (Fin 2)` presentation is unchanged.

Cross-block steps factor as an isomorphism through an omitted bottom followed by exactly one inner cell. Bounded indices use a terminal cutoff and trailing isomorphism; unbounded indices are final in the raw diagram. This handles arbitrary inner presentations, empty blocks, transfinite zero-cell gaps, and arbitrary pushouts via the existing `pushouts.RespectsIso` instance. No `IsStableUnderTransfiniteComposition`, `RespectsIso` necessity claim, or rejected counterexample is used.

## Checks at the final content

- Named `lake build --wfail` for Concatenation, Pruning, Continuity, Flattening, CellSubcomplex, and consumer: 2652 jobs passed (`.scratch/final-head-wfail.log`).
- Actual TauCetiTools `long_lines.py` on all four changed files: passed (`.scratch/long-lines.log`).
- Exact-base scoped environment lint against the allocated base: 174 declarations, 36 documentation checks, 13 environment linters, no findings (`.scratch/exact-base-lint.log`).
- Native LocalAxioms: 174 declarations, 0 violations (`.scratch/local-axioms.log`).
- Focused module-system audit: all 4 modules opt in (`.scratch/module-system.log`).
- Ordinary-import signature and `#print axioms` checks for generic flattening/idempotence, selected-cell membership, both concrete consumers, and the original one-cell witness: all exactly `propext`, `Classical.choice`, `Quot.sound` (`.scratch/signature.log`).
- Final disk check: 17 GiB available; no check dropped below 10 GiB. No full verifier, push, PR, issue, or comment was performed.
