# TauCeti#70404 note-26A final report

## Outcome

The complete repair is committed on `pr/sub-morse-triad-r5` at clean HEAD
**`e72fecff80c84c899f8d31ca58e86341e5c999a6`**. The exact base is
`e2c8ac2987a2e87e2003d6742532d36824f7ad20`. Only `TauCeti/` files were committed; the parent
branch/worktree, scripts, `.github/`, lakefile, dependency pins, and coordinator records were not
changed. There was no push, PR action, issue, comment, publication, full-library build, or full
verifier run, and no external CI result is claimed.

The two commits are:

* `8f0f218e3604c8f32dc36151db0a0f53489c1d12` — the complete mathematical repair;
* `e72fecff80c84c899f8d31ca58e86341e5c999a6` — a one-line proof comment explaining the relocated
  splice's public-equation rewrite.

The final exact-base diff is **+656 / -63 across eight files**:

* `TauCeti/Algebra/Order/Ring/Basic.lean`;
* `TauCeti/Geometry/Manifold/Boundary/Interior.lean`;
* `TauCeti/Geometry/Manifold/ContMDiff/Splice.lean` (new);
* `TauCeti/Geometry/Manifold/Morse/Cerf/Splice.lean`;
* `TauCeti/Geometry/Manifold/Morse/CriticalPoints.lean`;
* `TauCeti/Geometry/Manifold/Morse/Interior.lean`;
* `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean`;
* `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean` (new relative to base).

`TauCeti/Topology/Algebra/Support.lean` is identical to the base after the required deletion and
is therefore outside the final diff. Lean is `v4.38.0-rc2`; Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The existing package cache and symlink were preserved.

## Implemented changes

Original Cerf lines 86–129 (`Splice`) and 135–138 (`_root_.ContMDiff.cutoffSplice`) moved to the
new light `Geometry/Manifold/ContMDiff/Splice.lean`, with `ContMDiff/LineMap` as its only public
import. Cerf publicly re-exports it. Splice statements and proofs are unchanged; zero/one
normal-form equations also have `@[simp]` for the required bare-`simp` consumers.

The private triad interpolation and its four supporting declarations are gone. Every remaining
private interpolation statement uses the canonical `cutoffSplice` expression. The family-specific
Cerf proof uses the public splice equation instead of same-module definitional unfolding.

`InteriorApproximation` now uses sigma-compactness and obtains normality from
`Manifold.metrizableSpace I M`; only `Excellent` retains compactness. The ordered-semiring theorem
has the required noncommutative, subtraction-free signature and is applied in both weight orders.
The extension theorem is multiplicative with `[One N]` and generates the former additive theorem
via `to_additive`. The support-difference wrapper is deleted, and the interior Morse equivalence
has `@[simp]`.

External consumers cover light and re-exported splice computation/smoothness, both semiring weight
orders, both extension forms, the sigma-compact signature, and bare `simp`. `Counterexamples.lean`
checks the positive-weight-sum, `0<s`, sign, product-semiring, and splice endpoint obstructions.
Sigma-compact necessity is explicitly `declined`, not falsely claimed to have a counterexample;
`[One N]` is checked as necessary to state `1` and `mulTSupport`.

## Focused build and direct importers

`direct-importers.txt` records every actual direct importer, recomputed after the import edits.
`changed-modules.txt` has 8 modules and `focused-build-targets.txt` has 139 targets: those 8 plus
131 distinct direct importers. Per changed module, importer counts are 35, 20, 2, 0, 75, 2, 4,
and 0 respectively (the sum counts overlaps; 131 are distinct). All 139 compiled artifacts were
confirmed present.

Exact final build command (expanded in `focused-build-final-command.txt`):

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake build $(cat $S/focused-build-targets.txt) --wfail
```

Result in `focused-build-final.log`: **success, 24,058 jobs**, with
`TauCeti.Geometry.Manifold.Morse.Cerf.Splice` rebuilt at the final head. The earlier complete
candidate-1 build is in `focused-build.log`, also successful at 24,058 jobs. Disk checks precede
the builds (`df-focused-build.log`, `df-focused-build-final.log`, and the other `df-*.log` files):
all build starts had at least 15 GiB free, and no check approached the 10 GiB floor. The final
filesystem report has 24 GiB available.

## Exact-source and consumer replay

Every changed source and all nine core/consumer/axiom files was replayed with:

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean -DwarningAsError=true ABSOLUTE_FILE
```

`replay-final-status.txt` records **17/17 PASS**: eight changed sources plus `CoreSemiring`,
`SpliceConsumer`, `CerfSpliceConsumer`, `SemiringConsumer`, `ExtensionConsumer`,
`SigmaCompactConsumer`, `SimpConsumer`, `Counterexamples`, and `PublicAxioms`.
`Signatures.lean` also passed separately; `signatures.log` has all 24 changed public signatures,
including the generated additive theorem.

## Scoped lint, axioms, and module system

Exact-base scoped lint:

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake lint -- --base e2c8ac2987a2e87e2003d6742532d36824f7ad20
```

`scoped-lint-final.log`: 8 changed modules, **301 declarations**, 9 documentation checks, 13
environment linters, no findings; exact candidate diff +656/-63.

Native LocalAxioms:

```sh
$R/../.cache/tauceti/local-axioms/415af1829f155d3599f8b15b6f1f981c66c7cdba769d906fb9d23a35fc04707e \
  $S/changed-modules.txt TauCeti $WT/.lake/build/lib/lean
```

`native-local-axioms-final.log`: 8 modules, **307 compiled declarations, 0 violations**.
`replay-final-PublicAxioms.log`: **24 changed public declarations**, each using only `propext`,
`Classical.choice`, and `Quot.sound`.

The focused module-system check uses the repository's compiled-`.olean` `isModule` method only on
the eight changed modules, not its whole-tree executable:

```sh
TMPDIR=$R/.scratch python3 $R/.skill/tauceti-contribute/scripts/tauceti.py \
  --repo $WT lake env lean --run $S/FocusedModuleSystem.lean
```

`focused-module-system-final.log`: all 8 changed modules opt in. The ordinary-import Cerf consumer
independently proves public re-export.

## Style, spans, reuse, and review

* `long-lines-final.log` is empty: **0 lines over 100 characters** across all 8 changed sources
  and all 11 external Lean files (19 total), checked by the actual Tools `long_lines.py` and
  independently by `whole_branch_audit.py` using Python character counts.
  `line-check-files-final.txt` records the complete set and `line-check-final-summary.log` the result.
* `q5-spans-final.log`: **39 changed source declarations + 1 generated additive declaration**;
  all spans recomputed at the final head, maximum **47 lines**. Two longer Cerf proofs are
  unchanged from the base and are not changed declarations.
* `reuse-initial.log` and `reuse-final.log`: full current source name/statement searches for all
  40 declarations. `open-pr-search.log`: all 40 open-PR API searches completed; only #70404 itself
  was returned, with no other open PR.
* `whole-branch-audit.log`: every whole file passed each criterion in the required order, and
  the separate evidence-line check passed all 11 external Lean files.
  `SELF-REVIEW.md` records both candidate rounds and dispositions; `QUALITY.md` records the
  declaration-specific Q1–Q5, including all declined alternatives.
* `review-candidate-1.log` and `review-candidate-2.log` were produced by `review.py` with
  `TC_REPO=$WT`, `TC_MAIN=e2c8ac2987a2e87e2003d6742532d36824f7ad20`,
  `ML_REPO=$WT/.lake/packages/mathlib`, and `ML_REV=HEAD`. The second has the intended nonempty
  eight-file scope. Remaining heuristic leads are dispositioned in `REVIEW-DISPOSITIONS.md`.
* `git diff --check` produced no output (`git-diff-check-final.log`). The final status contains no
  modified or untracked files (`final-status.log`).

## Final source hashes

Recorded by `sha256sum` in `final-hashes.log`:

| File | SHA-256 |
|---|---|
| `Algebra/Order/Ring/Basic.lean` | `0c636d162a0c19fdf672828f9c431b124eda088ba5f1e29281742dfcd05c531a` |
| `Geometry/Manifold/Boundary/Interior.lean` | `aa6996562a82b8e4fde533e0fa01b9bb946bfe5e78d9644e360c6d9b366c7774` |
| `Geometry/Manifold/ContMDiff/Splice.lean` | `65eec08be9c0a0fe0e503e9510d1f4e81f27b621bbdfa4be287930f52bea88f1` |
| `Geometry/Manifold/Morse/Cerf/Splice.lean` | `d4675be46134ab7891f3a6d317dce070770b0ac9eda803d3a079b84415050afb` |
| `Geometry/Manifold/Morse/CriticalPoints.lean` | `4c5f9330b502313bc8bc6da6efba36c185724699c3a7f51a6498cccec52d75bd` |
| `Geometry/Manifold/Morse/Interior.lean` | `659e670fc2b5b4d886a629dec26325428477d3bc08dd3e2d06b8a6bca007f12d` |
| `Geometry/Manifold/Morse/Triad/Basic.lean` | `16162341cfa3ca34c1685309340d47fc2552412fc9c7c1ceb2bf242d9c3ba47e` |
| `Geometry/Manifold/Morse/Triad/Existence.lean` | `39a87dcbb12161abaedaea9a735e9ad2d294e56e24fccd6799bcdec4ca2ab221` |

Independent evidence reviews identified one 101-character line in `Counterexamples.lean` and the
omission of the changed `mapsTo_criticalPoints_Ioo` proof from the quality inventory. The line was
wrapped and replayed, and the declaration's Q1–Q5, source/base/open-PR searches, signature, span,
and axiom evidence were added. The corrected inventory is 39 source declarations plus one generated
additive theorem, with 24 public declarations. These were evidence-only corrections and required no
TauCeti source change or new commit.

All deliverables are in `.scratch/morse-triad-r5/`: `INTERFACE.md`, `REPORT.md`, `QUALITY.md`,
`SELF-REVIEW.md`, and `REVIEW-DISPOSITIONS.md`, together with the consumers and verification logs.
