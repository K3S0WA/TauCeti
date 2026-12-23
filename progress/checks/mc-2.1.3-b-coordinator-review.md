# ModelCategories §2.1.3 Direction B — coordinator acceptance

Accepted `e6437120d7769c79590fc0551c5d39c0aa1995fb` on `al/derived-adjunction`, based on
`c4dbf14f1b9928eb6e4e69b96b3cadb125523ef6`. The exact three-file, 337-line change is:

- `TauCeti/CategoryTheory/Functor/Derived/Adjunction.lean`, 65 lines, SHA-256
  `890893b96c18a3c76d855d3e794a05807c31b0481fd669720d9623645ba75a84`;
- `TauCeti/AlgebraicTopology/ModelCategory/DerivedAdjunction.lean`, 137 lines, SHA-256
  `f81d4986587f172b56488a03df74cecaca4dadcc8b08cb093b810e0799e1d43f`;
- `TauCeti/AlgebraicTopology/ModelCategory/DerivedAdjunctionConsumer.lean`, 135 lines, SHA-256
  `0f59ddead1d52227d8943e49351491960772d202d3d3877109c578ffd1b3d4ad`.

## Statement and mathematical review

`CompatibleDerivedAdjunction` packages a genuine adjunction and the exact unit/counit equations.
Its canonical constructor uses `Adjunction.derived'`, `derivedη` and `derivedε`, with the two public
fields discharged by their fac-app lemmas. Thus it is not a renamed bare adjunction or an adjunction
with unrelated structure maps. The generic module is an appropriate canonical home for this
reusable absolute-pair API.

The Quillen specialization supplies the two accepted absolute-composition instances, actual
canonical total left/right derived pairs, both public compatibility equations and the exact
Suggested `exists_derived_adjunction`. The corollary discharges its derived-existence arguments
internally and adds no hypotheses. The trivial-Type consumer proves the model axioms, installs
actual canonical derived pairs and applies both equations at `PUnit`.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 46 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **2,170-job** `--wfail` three-module build and all three
  warning-fatal source replays passed.
- The independent roadmap-shaped statement audit compiled warning-fatally. All 20 principal axiom
  reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **53 declarations across three modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **53 declarations with 13 environment
  linters**. The explicitly scoped three-module system check passed.
- Three-file TauCeti-only scope, clean worktree, `git diff --check` and a declaration-level
  forbidden-construct scan all passed. Maximum declaration span is 46 and widths are at most 100.
- An initial shell scan falsely matched the word “axiom” in a mathematical comment, not a
  declaration; the corrected anchored scan found no forbidden constructs. MISTAKES.md entry 232
  records that harness false positive. The replay itself ran foreground for about three minutes
  after a background promise; entry 233 records that workflow error.

This is local acceptance as a second independent solution, not integration, full verification or
external CI. Direction A is selected for integration because its direct two-module proof is
slightly smaller (309 versus 337 lines); B's general compatibility package remains an accepted
alternative and they are not stacked. No full verifier, push, PR, issue, comment or publication
is claimed. Accepted at 2026-12-23T05:40:37Z.
