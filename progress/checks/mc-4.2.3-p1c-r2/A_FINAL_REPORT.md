# MC 4.2.3 direction A — coherent prefixes and a concrete stabilization obstruction

## Exact revision and scope

- Allocated base: `b25e835fdbc46b6a629f9bb8b8de08bf6a09becc`.
- Clean head: `093ba25b53bc0c8879d39521b50daf061327d9e3` on
  `pr/cell-filtered-presentation-r2`; the merge-base is the allocated base.
- Changed sources, all under `TauCeti/CategoryTheory/SmallObject/CellSubcomplex/`:
  `Union.lean`, `Short.lean`, `Filtered.lean`, `Extension.lean`, `BaseExtension.lean`,
  `TerminalCell.lean`, `GenericStrict.lean`, `DirectG.lean`, and `Prefix.lean`.
- The scoped diff is +2958/-1, below the 3000-line review cap. The two superseded strict
  modules and the staged strict-union packaging were removed; no strict-union/cutoff route is
  used by the new prefix construction.

This is not filtered exhaustion and not the pseudo-generating model-structure theorem.

## Established mathematics

`GenericStrict.lean` parameterizes strict attachment data by one fixed total attachment `G` and
proves rigidity of strict inclusions. `DirectG.lean` transports that data through the explicit
base-extension and terminal-cell constructions. The construction uses explicit pushouts, not
`Under.pushout`.

`Prefix.lean` constructs a full-index cutoff by `prefixObj d m k = d.F.obj (min k m)`. Thus all
transitions remain ordinary `d.F.map`s and no generator equality or subtype reindexing is needed.
Explicit `prefixObjIsoOfLe/Ge` isomorphisms handle dependent comparisons. The file proves:

- the full colimit and every limit-prefix colimit of the cutoff;
- `cutoffFull`, its strict data, and `bounded_cutoffFull`;
- the ordinary inclusion `cutoffFullTo` and strict inclusion `cutoffFullToStrict`.

`GenericStrict.lean` also proves `originalStageIsColimitOfCoverage` in ordinary and strict forms:
cell coverage makes every original stage, not only the original arrow, a filtered colimit. This
is the input required by terminal attaching-map stabilization. `attaching_stabilizes` is retained.

## Exact remaining obstruction

Simpson's successor case needs to stabilize a `<κ` family of attaching maps over the bounded
strict-object index. The available lemma requires `[EssentiallySmall.{wκ} α]` and
`[IsCardinalFiltered α κ]`. At `κ : Cardinal.{wJ}`, the required small skeleton of bounded strict
objects has not been constructed. `checks/EssentialSmallness.lean` demonstrates the exact failure:
`EssentiallySmall.{wJ} (StrictObjectG h G)` is not synthesized (`checks/smallness.log`). It only
succeeds at `max (max u v) wJ`; raising the universe does not supply the corresponding
presentability lift and is not a valid workaround.

The existing short-cell theorem gives a `<κ` presentation and presentable stages, but it does not
reconstruct a strict object or strict morphisms. Consequently it does not by itself prove the
small-skeleton statement. The precise missing ingredient is therefore a small model of bounded
strict objects, or a stabilization theorem for the large filtered index. This is an API/mathematical
gap, not a counterexample to Simpson's theorem.

Still absent are the transfinite small-diagram upper-bound induction, bounded/cofinal limit cases,
full cell coverage, the resulting filtered presentation, the solution-set/Smith assembly, and all
model-category class computations. No Corollary 8.7.7 or MC 4.2.3 claim is made.

## Checks at the clean head

- All nine changed modules: `--wfail` build PASS, 2680 jobs (`checks/final-all-build.log`).
- Warning-fatal replay of every changed source: PASS (`checks/*-replay.log`).
- Ordinary-import consumer: PASS; all six principal axiom reports are exactly `propext`,
  `Classical.choice`, and `Quot.sound` (`checks/consumer.log`).
- Native LocalAxioms on the three new generic/prefix modules: 235 declarations, zero violations
  (`checks/native-axioms.log`).
- Exact-base scoped lint: 9 modules, 730 declarations, 157 documentation checks, 13 environment
  linters, no findings (`checks/scoped-lint.log`).
- Focused module-system check: 3/3 (`checks/module-system.log`). Actual `long_lines.py`: PASS.
  Declaration spans: maxima 30, 40, and 42, all below 50. All files have lines at most 100 and
  are below 1250 lines. `git diff --check` and the forbidden-construct scan: PASS.
- Disk remained 17 GiB available. No full verifier, external CI, push, PR, issue, comment,
  publication, or stacked-PR claim is made.
