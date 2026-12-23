# ModelCategories §2.1.3 Direction A — coordinator acceptance

Accepted `5b0e6711357725cde6cf51dd2e3395e05467f63a` on `pr/derived-adjunction`, based on
`c4dbf14f1b9928eb6e4e69b96b3cadb125523ef6`. The exact two-file, 309-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/DerivedAdjunction.lean`, 187 lines, SHA-256
  `58631fa136f329bffd4af521d36c3498442cc0bdfa4819e7ae5ab5b89fb00902`;
- `TauCeti/AlgebraicTopology/ModelCategory/DerivedAdjunctionConsumer.lean`, 122 lines, SHA-256
  `57dade112730b90aefcc19932f33b4f0bfa2b51c5ce64c1e39b3a4fcd97d7324`.

## Statement and mathematical review

The canonical total left/right derived pairs are defined from the accepted Quillen existence
theorems and are identified as derived pairs by public classification lemmas. The two
absolute-composition instances required by Mathlib are exactly the accepted left/right Quillen
postcomposition results. `Quillen.derived` is Mathlib's `Adjunction.derived`, not an unrelated
adjunction. `derived_unit_comp` and `derived_map_counit` are respectively `derivedη_fac_app` and
`derivedε_fac_app`, preserving the roadmap's α/β and unit/counit orientations.

`exists_derived_adjunction` preserves the Suggested quantifier order and both compatibility
equations verbatim. No existence or universality hypothesis is added. The identity-adjunction
consumer uses actual canonical total derived pairs and applies both equations at every object and
jointly at the initial object, rather than supplying assumed witnesses or `#check`-only evidence.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 46 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,456-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- The independent audit elaborated the exact Suggested statement by direct application of the
  public corollary. All 21 principal axiom reports contain only `propext`, `Classical.choice` and
  `Quot.sound`.
- Native LocalAxioms checked **38 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **38 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and forbidden-construct scan all
  passed. The largest declaration span is 23 lines and widths are at most 100 columns.
- The coordinator replay ran foreground for about four minutes after a background promise;
  MISTAKES.md entry 231 records that workflow error.

This is local acceptance, not integration, full verification or external CI. Direction B remains
active on its general absolute-pair alternative. No full verifier, push, PR, issue, comment or
publication is claimed. Accepted at 2026-12-23T05:23:56Z.
