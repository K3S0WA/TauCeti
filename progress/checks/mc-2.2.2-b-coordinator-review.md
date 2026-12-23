# ModelCategories §2.2.2 Direction B — coordinator acceptance

Accepted `6f61efbe089ceaec2ffb810425577f5d6033e5a1` on
`al/quillen-equivalence-closure`, based on `82babaada0e0c062956479a137ddd6d24ec065a3`.
The exact two-file, 311-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceClosure.lean`, 226 lines, SHA-256
  `bd7671ead438b95c4ce86229204f138b21015f3891530afe4c4d3ad45fd33f9a`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceClosureConsumer.lean`, 85 lines,
  SHA-256 `472b9c779518979314fb2a74f6aecb83aa4de94ebeea089c45caf84016c97652`.

## Statement and mathematical review

The cofibrant-to-cofibrant localizer uses preservation of cofibrant objects and initial objects;
its composite with the cofibrant inclusion recovers the accepted restricted localizer. The generic
localization-lift natural isomorphism identifies a composite induced localizer with the composite
of the induced functors, yielding composition and both cancellation cases without invoking
`DerivedComposition`. The identity theorem retains both explicit model-structure terms, transports
weakness along `hW`, and preserves the left-Quillen premise. All three roadmap closure cases and
the identity clause are present.

The consumer applies all three cases, the restricted-cofibrant formulation and the explicit
identity theorem, then obtains the actual canonical total left and right derived equivalences of
the composite. No properness, accessibility or stronger hypothesis is added.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 39 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,474-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- All 16 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **29 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **29 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan all passed. Declaration spans are below 50 and widths at most 98.
- The coordinator replay ran foreground for about four minutes after a background promise;
  MISTAKES.md entry 242 records that workflow error.

This is local acceptance as a complete solution, not integration, full verification or external
CI. Direction A remains active on its derived-composition alternative. No full verifier, push, PR,
issue, comment or publication is claimed. Accepted at 2026-12-23T08:45:02Z.
