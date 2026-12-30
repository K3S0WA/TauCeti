# MC §6.2.5 completion report

## Result

Completed all three statements of MC §6.2.5 on branch `mc/diagram-homotopy-colimits`, at exact
committed HEAD `4c65f6b562f5237b39c30cb596b1f92db31c9ce6`. The worktree is clean. The target diff
is +310/−3 across exactly three `TauCeti/` files, against
`a9bd1025b3d11cf379d0083f94408e05590bc306`. The final commit corrects the restricted-cofibrancy
docstring to its proved one-way claim; no statement or proof changed.

* Generic terminal-object criterion and right-adjoint/final restriction:
  `HomotopicalAlgebra.Quillen.isHomotopyColimitCocone_iff_weakEquivalence_app_of_isTerminal` and
  `..._whisker_of_isRightAdjoint`, with `isCofibrant_whiskerLeft` for restricted replacements.
* Generic localized constant/Kan composition: `homotopyConstRestrictionIso`,
  `homotopyLeftKanMap_homotopyColimitMap_comp`, and
  `isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff`.
* Accessible projection and final corollaries:
  `isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_prodFst_iff` and
  `isHomotopyColimitCocone_whisker_of_isRightAdjoint_accessibleProjectiveModelCategory`.

The projection uses the accepted §6.2.4 arbitrary-localization pointwise criterion, then the
generic Kan/colimit composition and localization transports. The composite is exactly
`(Cocone.precompose η).obj (c.whisker (CategoryTheory.Prod.fst D D'))`. No terminal-object
condition or right-adjoint assumption is added to the projection factors.

## Final candidate and source hashes

`final-hashes.txt`:

```text
candidate=4c65f6b562f5237b39c30cb596b1f92db31c9ce6
ad4710a705ea585c886c55a4658bcb75d9168273fd2bf26f6b0210eaddd972a5  HomotopyKanExtensions.lean
4ee43a63022b655adb7d0ccda0bb0fdedc3197e7d040a5a5917307706d82170f  DerivedColimits.lean
308c6dbd449916a99ff01697177015a88972f2442fff0217e51fc7487ec47ad4  AccessibleDiagram.lean
```

`final-stat.txt` and `final-status.txt` confirm the diff and clean `TauCeti`-only HEAD.
`final.diff` is the exact target diff.

## Changed modules and direct importers

Changed modules (`modules.txt`):

```text
TauCeti.CategoryTheory.Localization.HomotopyKanExtensions
TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits
TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram
```

Actual direct importers (`direct-importers.txt`):

* `AlgebraicTopology/ModelCategory/DerivedKan.lean`;
* `AlgebraicTopology/ModelCategory/DerivedColimitsConsumer.lean`;
* `AlgebraicTopology/ModelCategory/HomotopyCocartesianPushout.lean`;
* `AlgebraicTopology/ModelCategory/AccessibleDiagram.lean` itself, already changed.

No other module directly imports `AccessibleDiagram`.

## Exact verification commands and outcomes

All Lean/Lake commands used the required `tauceti.py --repo` wrapper and `TMPDIR` under the project
scratch. At every build there was more than 15 GiB free; the final `df` reported about 24 GiB.

### Changed modules and actual direct importers

```sh
python3 "$R/.skill/tauceti-contribute/scripts/tauceti.py" --repo "$WT" lake build \
  TauCeti.CategoryTheory.Localization.HomotopyKanExtensions \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimits \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedKan \
  TauCeti.AlgebraicTopology.ModelCategory.DerivedColimitsConsumer \
  TauCeti.AlgebraicTopology.ModelCategory.HomotopyCocartesianPushout --wfail
```

**PASS, 4,980 jobs**, recorded in `final-build.log`. No full-library build or full verifier was run.

### Source and consumer replays

For each of the three changed sources and each of `Consumers.lean`,
`LocalizationConsumers.lean`, and `PublicAudit.lean`:

```sh
python3 "$R/.skill/tauceti-contribute/scripts/tauceti.py" --repo "$WT" \
  lake env lean -DwarningAsError=true ABSOLUTE_FILE
```

**PASS** in `homotopy-kan-replay.log`, `derived-colimits-replay.log`,
`accessible-diagram-replay.log`, `consumers.log`, `localization-consumers.log`, and
`public-audit.log`.

The Type-0 consumer exercises both terminal directions, the nonidentity terminal selection
`Discrete.{0} PUnit ⥤ Fin 2` with an explicit adjunction, and projection compatibility. It checks
`composite_ι` and `composite_pt`. The independent-universe/localization consumer exercises all
three arbitrary-localization forms. All axiom reports are only `propext`, `Classical.choice`, and
`Quot.sound`.

### Exact-base scoped lint

```sh
python3 "$R/.skill/tauceti-contribute/scripts/tauceti.py" --repo "$WT" \
  lake lint -- --base a9bd1025b3d11cf379d0083f94408e05590bc306
```

**PASS** in `scoped-lint.log`: +310/−3 across three files, 210 declarations and 13 environment
linters, no findings.

### Native LocalAxioms

```sh
export ELAN_HOME=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/.cache/open-math-skills/tauceti/elan
export PATH="$ELAN_HOME/bin:$HOME/.local/bin:$PATH"
cd "$WT"
UV_OFFLINE=1 uvx --from \
  git+https://github.com/TauCetiProject/TauCetiTools@46c668fd679f74a269689771bf9b8f2acd67a448 \
  tauceti-tools script local_checks.py axioms \
  --base a9bd1025b3d11cf379d0083f94408e05590bc306 --modules "$S/modules.txt"
```

**PASS** in `native-axioms.log`: 95 + 31 + 87 = **213 declarations, zero violations**.
The earlier incompatible-header failure was from accidentally using system Lean; the recorded
successful run uses the required pinned `v4.38.0-rc2` toolchain.

### Focused module-system audit

```sh
UV_OFFLINE=1 uvx --from \
  git+https://github.com/TauCetiProject/TauCetiTools@46c668fd679f74a269689771bf9b8f2acd67a448 \
  tauceti-tools script local_checks.py module-system \
  --base a9bd1025b3d11cf379d0083f94408e05590bc306 --modules "$S/modules.txt" --scoped
```

**PASS** in `module-system-focused.log`: all three modules opt into the module system.

### Long lines and declaration spans

```sh
python3 "$TOOLS/tauceti_tools/assets/scripts/long_lines.py" \
  "$WT/TauCeti/CategoryTheory/Localization/HomotopyKanExtensions.lean" \
  "$WT/TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean" \
  "$WT/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean" \
  "$S/Consumers.lean" "$S/LocalizationConsumers.lean" "$S/PublicAudit.lean"
python3 "$S/declaration_spans.py" \
  "$WT/TauCeti/CategoryTheory/Localization/HomotopyKanExtensions.lean" \
  "$WT/TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean" \
  "$WT/TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean"
```

**PASS**: `long-lines.log` is empty of findings; `declaration-spans.log` has maxima
48 (Kan), 50 (derived colimits), and 50 (accessible diagram). The generic final-restriction proof
was factored to exactly 50 after the check found 59.

### Diff check

```sh
git -C "$WT" diff --check a9bd1025b3d11cf379d0083f94408e05590bc306..HEAD
```

**PASS** in `diff-check.log`.

### Iterative review commands

Initial base wiring used `review.py BASE BASE` and produced an empty inventory, not candidate
evidence. Every coherent candidate used:

```sh
TC_REPO="$WT" TC_MAIN=a9bd1025b3d11cf379d0083f94408e05590bc306 \
ML_REPO="$WT/.lake/packages/mathlib" ML_REV=HEAD \
python3 "$S/review.py" ACTUAL_CANDIDATE_SHA a9bd1025b3d11cf379d0083f94408e05590bc306
```

Rounds are in `review-round1.log` (`a4610f7d83e`), `review-round2.log` (`b102fbb10e6`),
`review-round3.log` (`4b73cabf657`), `review-round4.log` (`d00b314f685`), and
`review-round5.log`/`review-final.log` (`4c65f6b562f`). Each has a nonempty, correctly scoped
three-file inventory. Round 5 records the judge-identified docstring repair and its fresh focused
gate; all earlier round histories are preserved. `SELF-REVIEW.md` and `REVIEW-DISPOSITIONS.md` record every
whole-file criterion pass and every disposition. `QUALITY.md` contains fresh declaration-specific
Q1–Q5 for all eight public declarations and local instance/proof terms. `reuse-initial.log` and
`reuse-candidate.log` contain the actual full TauCeti/Mathlib searches.

## Boundaries

No push, PR, issue, comment, publication, external CI claim, full-library build, full verifier,
GT3.1/GT3.2 work, GT3.2.14, §3.3, TauCetiRoadmap#285 activity, or second roadmap target was started.
No coordinator record, script, `.github` file, lakefile, dependency pin, or other worktree was
modified. The `.lake/packages` symlink remains intact. Open-PR reuse searching was declined under
the no-PR-activity boundary; full current TauCeti and pinned Mathlib were searched.
