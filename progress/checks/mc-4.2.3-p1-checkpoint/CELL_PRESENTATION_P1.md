# P1 cell-presentation checkpoint and exact obstruction

## Status

This is an independent cell-presentation result, not another model-packaging report. Simpson
Corollary 8.7.7 and the full pseudo-generating theorem are **not claimed**.

Head: `1b0af99301ec2232b619b69d4d47b75d8e37aa70` on
`al/pseudo-generating-model`, based on `6f70fd1947ce2c1362e5d619283a45923d0f8ede`.
The worktree is clean. The complete branch contains +1,032 TauCeti lines in seven files, of which
316 lines are the new P1 development. The earlier PG checkpoint at
`20eca379e6bc190c05441019b706fded7e6f6cfe` is preserved in history.

New P1 files in `verify-transfinite-projective-alt`:

- `TauCeti/CategoryTheory/SmallObject/CellPresentation.lean`
- `TauCeti/CategoryTheory/SmallObject/CellSubcomplex.lean`

Also extended:

- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition.lean`

The ordinary-import consumer is
`repo/.ultramath/smy2m99m1/m2/CellPresentationConsumer.lean`.

## Proved P1 results

### Presentability of cell stages and cutoffs

`isCardinalPresentable_obj_of_cell` proves that every stage of a `<κ` cell presentation is
κ-presentable when its base and both endpoints of every generator are κ-presentable.
`isCardinalPresentable_target_of_cell` proves the corresponding final-target statement, and
`isCardinalPresentable_cutoff` packages both endpoints of a cutoff.

The proof uses `SuccOrder.limitRecOn`, so the successor case has the necessary `¬IsMax j` premise.
Successor stages are colimits of the presentable span from the supplied pushout witness. Limit
stages use well-order continuity and `isCardinalPresentable_of_isColimit`, with the required
`HasCardinalLT (Arrow (Set.Iio j)) κ` derived from the index bound. This is a genuine transfinite
induction, not a statement-only schema.

`typeGeneratorArrowCell` is a concrete nonidentity one-cell presentation of
`PEmpty ⟶ PUnit` on `Type w`, reindexed to `Shrink.{w} (Fin 2)` so that the cell index and cardinal
live in the same universe. `typeGeneratorArrowTargetPresentable` checks the target theorem on it.

### Explicit selected-cell subdiagrams

`SubcellDiagram` formalizes Simpson's alternative inclusion data over a shared well-order:

- a selected set of cells;
- a continuous diagram and a chosen colimit;
- a natural transformation to the original cell diagram;
- at each selected cell, the same generator and two pushout squares, one for the subdiagram and
  one for the compatible original attaching maps;
- an isomorphism for each unselected transition.

`total` selects all cells and recovers the original presentation. `totalCell` proves its underlying
arrow is a cell with an identity bottom isomorphism, and `arrow_total_mem` gives the corresponding
`transfiniteCompositions` membership. `empty` is the constant, empty-selected-cell subdiagram, and
`arrow_empty_mem` proves its underlying identity is a length-zero cell.

`ofIsIso` and `isomorphisms_le_transfiniteCompositions` prove that every isomorphism is a cell of
length zero in any class. `SubcellDiagram.transition_mem` then proves **every** subdiagram
successor transition is a cell: selected steps use their one-cell pushout witness, and unselected
steps use the isomorphism result.

Finally, `SubcellDiagram.cellChain` packages the whole subdiagram as a transfinite composition
whose every step is itself a cell, and `arrow_iterated` gives its type exactly:

```text
(transfiniteCompositions (pushouts I)).transfiniteCompositionsOfShape J d.arrow
```

All public results used by the ordinary-import consumer have only the permitted axioms.

## Exact obstruction to Corollary 8.7.7

There are now two separately identified gaps, not a vague missing WFS theorem.

### 1. Idempotence/concatenation of transfinite cell compositions

`arrow_iterated` is one level of cell composition too deep. Reducing it to Corollary 8.7.7's
`transfiniteCompositions (pushouts I)` requires an idempotence or well-ordered concatenation
theorem for cell presentations. The current library does not provide it. The direct instance
check in `IdempotenceCheck.lean` fails with:

```text
failed to synthesize instance of type class
  (transfiniteCompositions.{w, v, u} P).IsStableUnderTransfiniteComposition
```

The required independent theorem is a named generic construction which, given a well-ordered
family of `P`-cell presentations, concatenates their well-orders and produces one `P`-cell
presentation. Lexicographic well-orders are available, but there is no categorical concatenation
API implementing them for `TransfiniteCompositionOfShape`. Proving `transition_mem` is not enough
to hide this issue: the steps are known to be cells, but composing them is exactly what remains.

### 2. Selected-cell reindexing and filtered small subcomplexes

An arbitrary selected-cell subdiagram need not have its selected cells in an initial segment.
Corollary 8.7.7 also needs reindexing by selected cells, cutoffs, filtered colimits of subdiagrams,
and Simpson's transfinite induction showing that κ-small subcomplexes are κ-filtered and exhaust
the original presentation.

A direct cutoff attempt was replayed and rejected, not committed. The exact output is retained in
`checks/cell-subcomplex-cutoff-failure.log`. After preserving separate index/subdiagram/original
arrow equalities, the selected-cell goals still include, for example,

```text
⊢ d.F.obj ↑(Order.succ k) = d.F.obj (Order.succ ↑k)
⊢ d.F.map (homOfLE ⋯) ≍ d.F.map (homOfLE ⋯)
⊢ (h.iic j).F.map (homOfLE ⋯) ≍ h.F.map (homOfLE ⋯)
```

and the unselected case reduces to an `IsIso` goal with the same dependent successor mismatch.
These are not proofs and no `eqToHom`/`erw` repair was committed. The failed definition was
removed. The obstruction is the missing attachment-reindexing API: an `IsPushout` square must be
transported coherently with its two attaching maps when successor objects in `Set.Iic` and the
ambient well-order differ only propositionally. A better formulation must make those objects
agree by construction or provide a single packaged reindexing theorem; scattered casts are not a
valid substitute.

Even after idempotence and this cutoff API, filteredness and exhaustion remain to be proved:
Simpson's successor case must stabilize attaching maps, and the limit case must treat both
bounded cells and `<κ` cofinal sequences. No small-subcomplex filteredness or colimit theorem is
claimed here.

## Independent continuation split

### P1a. Generic cell concatenation

Canonical home: `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition.lean` or a new
`.../TransfiniteComposition/Concatenation.lean`.

Construct lexicographic concatenations of cell presentations and prove idempotence of
`transfiniteCompositions`. Apply it to `SubcellDiagram.cellChain` to identify the underlying arrow
of every selected-cell subdiagram as a cell. This is independently useful for Simpson Lemma 8.7.2
and Theorem 9.9.4.

### P1b. Selected-cell reindexing and cutoff

Canonical home: `TauCeti/CategoryTheory/SmallObject/CellSubcomplex.lean`.

Define selected-cell order embeddings with bottom/top handling and a packaged attachment
reindexing operation. Prove cutoff and compatibility without heterogeneous repair goals. Reuse
P1a for the underlying cell class. Then construct filtered colimits of selected-cell subdiagrams,
with cell sets given by unions and colimits given stagewise.

### P1c. Filtered small-subcomplex presentation

Continue in the same canonical area. Prove Simpson Lemmas 8.7.1--8.7.5, Theorem 8.7.6, and only
then Corollary 8.7.7: every cell map is a κ-filtered colimit of κ-presentable cell complexes of
length `<κ`. P1a/P1b are prerequisites, not substitutes for this induction.

Direction A's natural-presentation and filtered-closure files were not copied or stacked into this
branch. This P1 work addresses a different missing primitive.

## Checks actually run

All Lean/Lake commands used `tauceti.py --repo` with the absolute worktree. Disk was checked
before builds/replays and stayed around 17 GiB, never below 10 GiB.

- Named `lake build --wfail` for all seven changed modules: PASS.
- Warning-fatal replay of `TransfiniteComposition`, `CellPresentation`, and `CellSubcomplex`:
  PASS. The other four modules were rebuilt with `--wfail` after the import change.
- `CellPresentationConsumer` warning-fatal replay: PASS; it checks the general theorem signatures,
  nonidentity one-cell target, total/empty subdiagrams, and total iterated-cell construction.
- Consumer `#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`.
- Actual `long_lines.py` on all seven sources and both consumers: PASS.
- Exact-base scoped lint: PASS, +1,032 lines in seven files, 217 declarations, no findings.
- Native `LocalAxioms`: seven modules, 217 declarations, zero violations.
- Focused compiled-artifact `isModule`: all seven modules pass.
- Declaration-span maxima: 8, 36, 33, 14, 22, 16, and 15 lines, all below 50.
- `git diff --check`: PASS. No `sorry`, new axioms, `native_decide`, metaprogramming, or
  `set_option` in committed TauCeti sources. The rejected cutoff is absent from committed code
  and its failing output is preserved separately.

No full verifier, push, PR, issue, or comment was run. Public #66090/#66097 remain packaging
blockers. This report is a verified P1 boundary and a new, precise algebraic/reindexing
obstruction; it is not a claim of Corollary 8.7.7 or Theorem 9.9.7.
