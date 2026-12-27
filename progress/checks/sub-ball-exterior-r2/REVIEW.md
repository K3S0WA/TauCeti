# Coordinator review — `pr/sub-ball-exterior-r2`

## Exact state and source fidelity

- Branch: `pr/sub-ball-exterior-r2`; clean worktree `verify-ball-exterior-compact-full`.
- Original PR head: `50a4fbd34cf2534d48b41206531178d9e1361f5e`.
- Upstream merge: `72a9c37eff0c45c7cebc7363b8197073a349221c`, joining that original head to
  `017645e1e702a05c75900a92601120c608b8fde3`.
- Accepted repair head: `23d6fe21e8491c9414c7f7f907f27d62661768f8`.
- Immutable local original `pr/sub-ball-exterior` remains `830d94306a…`; accepted #70406 remains
  `35da391c373cdcbb2434f0ecb4a89000d5fbbc58`.

The repair preserves the original mathematical construction. Moved definitions have the same
radial formula and literal open-ball codomain; the bounded atlas and radial API specialize at
`k = ∞` to the original smooth conclusions. `BallExterior.lean` differs from the mandated PR head
only by removing two `expose` attributes and making two helper theorems private. Public radial
characterization lemmas remain available, while an ordinary-import negative consumer confirms
that both private helper names are inaccessible.

The two collar declarations noted during independent audit (`IsBicollar.contMDiff_codRestrict_zero`
and `SmoothEmbedding.isBicollar_boundedRadialBicollar`) are inherited from the immutable original
PR head, not added by this repair. No new collar/gluing declaration was introduced, and the repair
did not delete the accepted construction it was instructed to preserve.

An independent Kimi audit (`smy5dh4l9`, one member, maximum reasoning) first found stale `C^k`
docstrings and questioned that inherited collar content. After the docstrings were corrected and
the original-head evidence checked, its corrected submission found no substantive gap in the five
requested repairs. The coordinator accepted that corrected audit. The auditor ran no Lean; the
checks below were run independently by the coordinator.

## Exact-head proof and quality gates

- `lake build --wfail` on all six changed modules: **11,974 jobs**, pass (`named-build.log`).
- Warning-fatal replay of every changed source: six passes, empty logs.
- Ordinary-import consumer (`ApiConsumer.lean`): pass, including general `NormedSpace` uses and
  finite-`C¹` bounded-atlas applications. **27** principal axiom reports contain only `propext`,
  `Classical.choice`, and `Quot.sound` (`api-consumer.log`).
- Negative private-boundary consumer: both old public helper names report `Unknown constant`
  (`private-boundary-consumer.log`).
- Native LocalAxioms: **310 compiled declarations, 0 violations** (`native-axioms.log`).
- Exact-base scoped lint: **+974/−4 across six files, 299 declarations, 13 environment linters,
  no findings** (`scoped-lint.log`). The two proposed simp attributes were removed after the
  retained earlier `simpNF` failure; the finding explicitly allowed this outcome.
- Actual `long_lines.py`: pass. Actual declaration/proof spans are at most 50; see
  `proof-spans.log` for the two conservative documentation-inclusive 51-line reports.
- Q1–Q5 and duplicate-search records: `QUALITY.md`, `duplicate-search.md`.
- Final compatibility command
  `git merge-tree --write-tree --name-only 23d6fe21e849… 35da391c373c…` exits 0 with output
  `86d98f1af003b30e13268a164d328411b2bb93c1`, no conflicts (`merge-tree-70406.txt`).

The exact driver transcript is `.scratch/second-note-20261227/final-review-driver.log`; hashes and
final clean status are copied to `final-state.log`. No full verifier, external CI, push, PR, issue,
or comment was performed. This is local acceptance at the pinned toolchain, not a GitHub review or
merge result.
