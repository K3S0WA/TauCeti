# MC §6.1.4 direct-importer continuation report

## Result

- Branch: `mc/diagram-proper`
- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-diagram-proper`
- Final committed HEAD: `192d32d83f4f4f8f277da7689f77b3594f26e603`
- Starting candidate: `b9fcd214ce514ef87ef89004585e18c9583e8369`
- Fixed target base: `20203270b5bd81abf6627a5193914a2763ce8ed4`
- Combined diff: **+245 / −48 across 19 `TauCeti/` files**; the continuation itself is +50 / −25
  across nine files. `git diff --check` passes and the worktree is clean.
- `final-combined.diff` contains the full combined diff against the fixed base;
  `continuation.diff` contains only this continuation's changes.
- No full-library build/verifier, §6.2.x work, dependency/lakefile/script/`.github` edit, push, PR,
  issue, comment, publication, or TauCetiRoadmap#285 change was performed.

All eight accepted MC §6.1.4 target statements and their source/target directions are preserved.
`AccessibleDiagram.lean` and `Projective/Diagram.lean` are byte-identical to the starting candidate
in the final continuation diff. The continuation adds no public or private declaration and changes
no theorem signature.

## Repaired importers

Nine existing modules required current-API or exposed consumer repairs:

1. **`QuillenFibrant.lean`** — opened `CategoryTheory.Functor` and replaced removed
   `IsRightQuillen.of` by the current two-field structure constructor.
2. **`DerivedColimits.lean`** — opened the current namespace; used
   `Adjunction.IsQuillen.isLeftQuillen`; replaced the two deleted cofibrancy wrappers by direct
   `isCofibrant_iff_of_isInitial` arguments. The whiskering proof explicitly uses
   `whiskeringRight_preservesColimitsOfShape` from a new implementation-only import. The final
   inline form adds no helper declaration and keeps the main proof at 49 lines.
3. **`Projective/WellOrder/Model.lean`** — used the current right-Quillen structure fields and
   `Adjunction.IsQuillen.isLeftQuillen`.
4. **`DerivedColimitsConsumer.lean`** — repaired its identity postcomposition and transported
   constant-diagram right-Quillen instances with the same current API.
5. **`HomotopyCocartesianPushout.lean`** — repaired private `colimConstAdjSpanIsQuillen` using the
   current structure fields and namespace.
6. **`HomotopyCocartesianPasting.lean`** — repaired private `spanColimConstAdjIsQuillen` likewise.
7. **`HomotopySquareConsumer.lean`** — repaired the constant-diagram instance in
   `id_isHomotopyCocartesian`.
8. **`HomotopyCocartesianPastingConsumer.lean`** — completed `id_rectangle_roundTrip` using
   `Arrow.ext`, `Arrow.mk_inj`, `Arrow.hom_ext`, and an exact `simp only` set. Plain `rfl` was
   checked and does not close the non-definitional nested-arrow equality.
9. **`QuillenFibrantConsumer.lean`** — replaced deleted `Adjunction.isQuillen_id` by the immediately
   preceding, exactly typed `identity_quillen_of_restricted`.

The first three are the coordinator's original failures. The next six were exposed by the complete
build/importer closure. The thirty-module build also contains ten actual importer additions:
`DerivedColimitsConsumer`, `HomotopyCocartesianPushout`, `HomotopyCocartesianPushoutConsumer`,
`HomotopyCocartesianPasting`, `HomotopyCocartesianPastingConsumer`, `LeftProperPushout`,
`HomotopySquareConsumer`, `CategoryTheory.Localization.HomotopyColimitsOpposite`,
`QuillenFibrantConsumer`, and `Projective.WellOrder.Cofibrant`. Only the first, second, fourth,
fifth, seventh, and ninth of those ten required source edits. The other four built unchanged.

The coordinator's `driver.log` records that its syntax-inventory assertion failed before its build.
The final `importers-expanded.log` was therefore computed directly from all source import lines.
It proves that `modules-build.txt` is exactly **19 changed modules plus all their direct importers,
30 modules total**, with no missing or extra module. Stale files outside this exact closure were not
pulled into the bounded task.

## Verification at the final HEAD

Every Lean/Lake command used
`$R/.skill/tauceti-contribute/scripts/tauceti.py --repo "$W"`, with `TMPDIR=$R/.scratch`. At least
45 GiB was free before the focused builds, exceeding the 15 GiB gate.

### Focused builds

```bash
python3 "$WRAP" --repo "$W" lake build --wfail "${MODULES_FROM_S/modules-build.txt[@]}"
```

Final result: `Build completed successfully (5018 jobs)` in
`build-thirty-inline-repair.log`. Earlier logs retain the three original failures and every
subsequent repair round; no full-library target was built.

### Warning-fatal replays and external consumers

`replay-sources.txt` lists the nine continuation-modified sources plus `AccessibleDiagram.lean` and
`Projective/Diagram.lean`. All **11 source replays** passed with `-DwarningAsError=true`; logs are
under `replays/`. The copied external audits also passed with the same option:

- `DiagramProperConsumer.lean`: the original finite and empty `Type w` consumer (`consumer.log`);
- `PublicAPI.lean`: public signatures and all **15 axiom reports** (`public-api.log`).

`axiom-summary.log` confirms that every report uses only `propext`, `Classical.choice`, and
`Quot.sound`.

### Native axioms and module system

```bash
"$CHECKER" "$S/modules-native.txt" TauCeti "$W/.lake/build/lib/lean"
python3 "$WRAP" --repo "$W" lake env lean --run "$S/ModuleSystemFocused.lean"
```

- Native LocalAxioms: **19 changed modules, 475 compiled declarations, 0 violations**
  (`native-axioms.log`).
- Focused module-system checker: **19/19 compiled module flags true** (`module-system.log`).

### Exact-base scoped lint

```bash
python3 "$WRAP" --repo "$W" lake lint -- \
  --base 20203270b5bd81abf6627a5193914a2763ce8ed4
```

`scoped-lint.log` confirms the exact base and reports **19 changed modules, 472 declarations, 83
documentation checks, 13 environment linters**, with zero new and zero ratchetable dot-notation
findings. The local source/header/import guards also pass.

### Lines, spans, and diff guards

- Official `long_lines.py`: **21 files (19 changed sources plus both external audits), zero
  violations** (`long-lines.log`).
- Changed declaration spans: **33 declarations, maximum 49** (`declaration-spans-changed.log`).
  The broad `declaration-spans-all.log` also records unchanged declarations in changed files; the
  changed-only inventory deliberately checks only declarations changed against the fixed base.
- `git diff --check 20203270…HEAD`: pass.
- Added-line guard: no `sorry`, `native_decide`, `meta import`, `set_option`, `#eval`, or forbidden
  run commands.
- Final worktree: clean at `192d32d83f4f4f8f277da7689f77b3594f26e603` (`final-state.log`).

## Actual-head review

`review.py <actual-SHA> <fixed-base>` was run after each of the three coherent committed repair
rounds, with the required repository environment. All three logs have the expected nonempty
19-file `## Files` inventory:

1. `87fc8a4e4ec9e9659e5b0876ed902feb8e5ded3c` — current-API repair round;
2. `29ac120eea63fbce674f42035c2eac3cc9e1feba` — short-lived private span helper;
3. `192d32d83f4f4f8f277da7689f77b3594f26e603` — final inline proof.

The second review's private-helper lead was resolved by removing that helper and restarting the
review. `REVIEW-DISPOSITIONS.md` addresses every import/re-export, public-use, private-properness,
and shared-constructor lead individually. The final complete official-rubric pass found no
unresolved defect. `SELF-REVIEW.md` records the per-criterion inspection, and `QUALITY.md` gives
fresh Q1–Q5 for all 33 changed declarations.

## Remaining limits

No external CI or publication result is claimed. The checks are focused on the final combined diff
and its exact direct-importer closure, as required; they do not certify unrelated stale modules
outside that closure. There is no non-mechanical mathematical blocker.
