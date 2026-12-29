# MC §6.2.1 final report

## Result

- Branch: `mc/diagram-kan`.
- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-diagram-kan`.
- Final HEAD: `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`.
- Fixed base: `192d32d83f4f4f8f277da7689f77b3594f26e603`.
- Target diff: **+144 / −3 in one `TauCeti/` file**, namely
  `TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`.
- `final-status.log`: clean worktree, exact HEAD, target inventory/stat, and passing diff check.
- `final-target.diff`: the complete submission diff. `final-importers.log`: no direct importers.
- `final-disk.log`: 44 GiB available, above the 15 GiB gate.

The four requested public results are proved:

1. `isQuillen_lanAdjunction_accessibleProjectiveModelCategory` proves
   `(f.lanAdjunction M).IsQuillen` for the explicit accessible projective structures on `D ⥤ M`
   and `D' ⥤ M`.
2. `isQuillen_ranAdjunction_accessibleInjectiveModelCategory` proves
   `(f.ranAdjunction M).IsQuillen` for the explicit accessible injective structures.
3. `isQuillen_whiskerRight_accessibleProjectiveModelCategory` proves
   `(adj.whiskerRight D).IsQuillen` for the accessible projective structures induced by a base
   Quillen adjunction `adj : F ⊣ G`.
4. `isQuillen_whiskerRight_accessibleInjectiveModelCategory` proves the corresponding injective
   result.

The Kan statements use independent index universes `w` and `w'`, with the accessibility instance
required by each fixed diagram construction. Their only Kan hypotheses are the exact existence
arguments of `f.lanAdjunction M` and `f.ranAdjunction M`; no new preservation condition is added.
Base postcomposition requires accessibility on `M'` only at the level needed by the named target
construction, together with the substantive `[adj.IsQuillen]` premise.

Projective results use the right-Quillen criterion and levelwise fibrations/trivial fibrations;
injective results use the left-Quillen criterion and levelwise cofibrations/trivial cofibrations.
The proofs reuse `lanAdjunction`, `ranAdjunction`, `Adjunction.whiskerRight`, the ten class
equations, and the current Quillen API. No cofibrant-generation, identity-functor, or one-structure
restriction was introduced. No §6.2.2 work was started.

## Consumers and interface audit

`INTERFACE.md` records the pre-proof signatures, universe treatment, public/private surface,
mathematical route, imports, and consumers. `reuse-initial.log`, `reuse-round1.log`, and
`reuse-round2.log` contain actual full-text searches, including duals and private declarations.

The ordinary external consumer `consumers/DiagramKanConsumer.lean` imports the changed module and
the existing `AccessibleConsumer` witness on `Type w`. It:

- applies projective Kan restriction to the nonidentity negation functor on the small finite
  discrete Boolean category and proves that functor is not the identity;
- applies injective Kan restriction to a functor with empty source;
- applies both postcomposition results to the concrete identity Quillen adjunction on `Type w`;
- checks both Kan signatures with independent index universes.

All four target results are therefore exercised, not merely compiled in their defining module.
No new library Consumer/Checks file was added. `PublicAPI.lean` gives all four signatures and
axiom reports; every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact verification commands and evidence

Set:
```bash
R=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo
W=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-diagram-kan
S="$R/.scratch/mc-6.2.1"
WRAP="$R/.skill/tauceti-contribute/scripts/tauceti.py"
TOOLS="$R/../.cache/uv/git-v2/checkouts/b7be95417f7fc7fa/c00ad20/tauceti_tools/assets/scripts"
BASE=192d32d83f4f4f8f277da7689f77b3594f26e603
export TMPDIR="$R/.scratch"
```

### Focused builds

Final changed-module build:
```bash
python3 "$WRAP" --repo "$W" lake build --wfail \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram
```
Result: success, 3368 jobs (`build-round2.log`). The base-only prerequisite build is in
`base-build.log`; it is not used as candidate evidence.

The external consumer's existing witness module was built with:
```bash
python3 "$WRAP" --repo "$W" lake build --wfail \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleConsumer
```
Result: success, 2750 jobs (`consumer-dependency-build.log`). This is the external consumer's
existing dependency, not a changed module or full-library build.

There are **no direct importers** of `AccessibleDiagram` at the final HEAD
(`final-importers.log`). No other direct-importer build was required.

### Warning-fatal replays

```bash
python3 "$WRAP" --repo "$W" lake env lean -DwarningAsError=true \
  "$W/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean"
python3 "$WRAP" --repo "$W" lake env lean -DwarningAsError=true \
  "$S/consumers/DiagramKanConsumer.lean"
python3 "$WRAP" --repo "$W" lake env lean -DwarningAsError=true "$S/PublicAPI.lean"
```
All three pass (`source-replay-round2.log`, `consumer-round2.log`, `public-api-round2.log`).

### Exact-base scoped lint

```bash
python3 "$WRAP" --repo "$W" lake lint -- --base "$BASE"
```
Result: one changed module, 58 declarations, three documentation checks, 13 environment linters,
no findings; dot notation reports zero new and zero ratchetable (`scoped-lint-round2.log`).
The scoped diff is +144/−3 in one file.

### Native LocalAxioms and module system

```bash
python3 "$WRAP" --repo "$W" lake env python3 "$TOOLS/local_axioms.py" \
  --modules "$S/modules.txt" --artifacts "$W/.lake/build/lib/lean"
python3 "$WRAP" --repo "$W" lake env lean --run "$S/ModuleSystemFocused.lean"
```
Results: 58 compiled declarations and zero violations (`native-axioms-round2.log`); the changed
module opts into the module system (`module-system-round2.log`).

### Lines, declaration spans, and diff checks

```bash
python3 "$TOOLS/long_lines.py" \
  "$W/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean" \
  "$S/consumers/DiagramKanConsumer.lean" "$S/PublicAPI.lean"
python3 "$R/.scratch/sub-accessible-pi/declaration_spans.py" \
  "$W/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean"
git -C "$W" diff --check "$BASE"..HEAD
```
Official `long_lines.py` passes. Character counting independently reports maximum 100 in the
changed source, 98 in the consumer, and 71 in `PublicAPI.lean`, with zero over-100 lines
(`character-lines-round2.log`). The four new declaration spans are 29, 36, 29, and 30; the
file-wide maximum is 36 (`declaration-spans-round2.log`). `diff-check-round2.log` and the final
status check pass.

## Iterative review and dispositions

The base wiring run is `review-initial.log`; it is not used as candidate evidence.

1. **Round 1**, `8111ce376f0118f5b95c0583529f339653a5259b`:
   `review-round1-candidate-8111ce376f0118f5b95c0583529f339653a5259b.log`.
   The only script leads were the four intentional public exports, all exercised externally.
   The full criterion pass found a documentation defect: Kan-existence hypotheses were not stated.
   All four docstrings and the module paragraph were repaired.
2. **Round 2**, final `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`:
   `review-round2-candidate-1d7cd117db2f7731a20c5413e55cf60f9ee78f0a.log`.
   Its inventory has one modified file and four public declarations. Every criterion was rerun
   over the whole changed file and combined submission diff. No unresolved defect remains.

`SELF-REVIEW.md` records both full criterion rounds. `REVIEW-DISPOSITIONS.md` records every
script lead and manual finding. `QUALITY.md` gives fresh per-declaration Q1–Q5 for both rounds;
Q3 is explicitly `declined` for retained substantive hypotheses where no checked counterexample
was supplied. No review or CI result outside this VM is claimed.

No full-library build or verifier, push, PR, issue, comment, publication, dependency-pin edit,
lakefile/script/`.github` edit, or TauCetiRoadmap#285 activity was performed.
