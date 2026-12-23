# ModelCategories §2.2.2 Direction A — coordinator acceptance

Accepted `049018f55ef0d94e51e0068c320336b0cde5eab8` on
`pr/quillen-equivalence-closure`, based on `82babaada0e0c062956479a137ddd6d24ec065a3`.
The exact two-file, 312-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceClosure.lean`, 228 lines, SHA-256
  `4963ba7a20c14c4a4a626f8e3650c1b987685d3a372ecadc1f18a0ee653f3cc7`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenEquivalenceClosureConsumer.lean`, 84 lines,
  SHA-256 `03ba9f009c5e8dbf0bf147a495667bff5f1d8e105494f6501e343d5260f6dbe1`.

## Statement and mathematical review

`totalLeftDerivedCompIso` is an actual natural isomorphism from the canonical total left derived
functor of `F ⋙ H` to the composite of the canonical total left derived functors. It is obtained
from the accepted derived-pair composition theorem and `Functor.leftDerivedUnique`; its public
`_hom_fac` theorem proves compatibility with the two derived counits. Transport along this
isomorphism and ordinary two-out-of-three for equivalences prove composition and both cancellation
cases, not merely composition.

The identity theorem retains arbitrary explicit model-structure terms `MC` and `MC'`, their
weak-equivalence equality and the explicit Quillen premise. The direct adjunct criterion reduces
identity weakness to the given equality; it does not identify the two model structures themselves.
The concrete cochain-complex consumer applies the comparison, its counit equation, all three
closure cases and the explicit two-structure identity theorem. No properness, accessibility,
smallness or additional resolution premise occurs.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 39 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,476-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- All 13 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **29 declarations across two modules, zero violations**, including
  the compiled `isModule` flag for both modules.
- Exact-base scoped lint passed source/header guards and **29 declarations with 13 environment
  linters**.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan passed. Declaration spans are below 50 lines and widths at most 100.
- The member's earlier broad module-system sweep failed on unrelated unbuilt cache-only modules;
  the applicable two-module compiled checks passed instead. No dependency-wide module-system pass
  is claimed.

This is local acceptance as a complete solution, not integration, full verification or external
CI. Direction B was independently accepted earlier. A is retained as the canonical
derived-composition alternative; B is selected for integration because its restricted-localizer
proof needs only `QuillenEquivalence`, rather than also importing `DerivedComposition`, and its
`IsQuillenEquivalence` namespace gives the idiomatic dot-notation API. Accepted at
2026-12-23T08:55:45Z.
