# AccessibleLimits §3.1.1 Direction B — coordinator acceptance

Accepted `f48c82be7ebcc3d718478c5b1c0ee4c3f597737a` on
`al/categorical-pullback-accessible`, based on `00c46af382e862281f8504af40f6ee375628790a`.
The exact change is:

- new 702-line `TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/AccessibleLimits.lean`,
  SHA-256 `5ba53bd0b53d202a94f380635d9ec0ff010950742557b52bee4aad00a665b7a1`;
- 270 added lines in `TauCeti/CategoryTheory/Presentable/Pi.lean`, full-file SHA-256
  `067f0e0ae5c30833c9cf562d96130fdc3d4eea15203d9e88f0187b87f2785410`.

## Statement and mathematical review

The inserter into `B × B` has objects `(a,c,θ',θ'')`, and the `Fin 2` joint equifier imposes exactly
`θ' ≫ θ'' = 𝟙` and `θ'' ≫ θ' = 𝟙`. The accessibility route is independent of Direction A:
`inversePairProperty_eq_cardinalInd` rewrites the packed joint equifier as an ordinary equifier and
applies `EquifierAccessible.equifier_eq_cardinalInd`, not §1.2.5's accessibility theorem. Generic
`cardinalInd` results then give accessibility and ambient-detected presentability.

`inversePairToPullback` is full, faithful and essentially surjective, with explicit preimages from
`pullbackToInversePair`; `inversePairEquivalence` is therefore a genuine equivalence, with both
projection compatibilities. Transport through its counit gives the exact componentwise
presentability iff and both projections' filtered-colimit, ordinal-chain-colimit and
presentable-object conclusions. The final signatures preserve regular `κ`, `ℵ₀ ≤ lam < κ`, the
stated accessibility/chain assumptions, and both `F.PreservesCardinalPresentable κ` and
`G.PreservesCardinalPresentable κ`. There is no accessibility premise on the pullback and no
one-sided presentability premise.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 57 GiB free before the replay.

- Actual TauCetiTools `long_lines.py`, both warning-fatal source replays and the **2,824-job**
  `--wfail` build passed.
- A new ordinary-import coordinator consumer checked the actual equivalence, both explicit
  comparison functors, fullness/faithfulness/essential surjectivity, both projection
  compatibilities, all eight roadmap conclusions, both inverse equations and concrete `PUnit`
  non-vacuity. The separate statement replay passed.
- Nine principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
  Native LocalAxioms checked **201 declarations across the two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **201 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and forbidden-construct scan all
  passed. Maximum raw declaration span is **48** in the target and **45** in `Pi.lean`, with maximum
  width **100** columns.

The coordinator's first added consumer used `def` for a proposition and failed `defProp`; changing
only that consumer declaration to `theorem` fixed the harness. The continuation of the replay also
ran foreground rather than as a background job. Neither was a candidate failure; MISTAKES.md
entries 220–221 record them.

This is local acceptance as a second alternative, not full verification, integration, delivery
selection or external CI. Direction A `2aa4be912da8e79330f092fb50e3ffad772cda75` is selected for
integration because its 908-line diff and 164 declarations are smaller than B's 972-line diff and
201 declarations while supplying the same eight public roadmap conclusions. The alternatives are
not stacked. No full verifier, push, PR, issue, comment or publication is claimed. Accepted at
2026-12-23T02:34:25Z.
