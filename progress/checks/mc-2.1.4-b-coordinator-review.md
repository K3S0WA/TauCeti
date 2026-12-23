# ModelCategories §2.1.4 Direction B — coordinator acceptance

Accepted `a07c08d1b2bd47b48993064fa664957e1df52c3b` on
`al/quillen-fibrant-characterization`, based on `97de7451744906b74a4b7816253f0fb46829d16d`.
The exact two-file, 207-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenFibrant.lean`, 128 lines, SHA-256
  `143594b24e03d09eec1310ab0e809431bbdda435468733f3887a360f43614f62`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenFibrantConsumer.lean`, 79 lines, SHA-256
  `7cef26fd63a5600b5a36fc05c4b7e1c01f1d2e1266729fb2faf63d0d012f44f9`.

## Statement and mathematical review

The independent Joyal–Tierney route resolves the target, factors the composite and uses the
diagonal's two localized inverse composites to make it split mono and split epi, hence an
isomorphism. `weakEquivalence_iff_isIso_map` then detects the original weak equivalence. Adjoint
lifting proves `IsLeftQuillen F` directly rather than extending the right-adjoint argument.

The final statement is exactly `adj.IsQuillen` iff `F` preserves cofibrations and `G.map p` is a
fibration whenever `Fibration p` holds with **both** `IsFibrant X` and `IsFibrant Y`. No properness,
functorial-factorization, accessibility or stronger preservation premise appears. The genuine
cochain identity consumer applies both directions. The second commit fixes the initial scoped-lint
findings (six local-instance docstrings and an unused cofibration parameter) without changing the
mathematical statement.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 44 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,410-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- An independent roadmap-shaped exact statement check compiled. All four principal axiom reports
  contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **16 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **16 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan all passed. Maximum declaration span is 42 and widths are at most 100.
- The coordinator replay ran foreground for about three minutes after a background promise;
  MISTAKES.md entry 235 records that workflow error. The member's earlier lint findings are entry
  236.

This is local acceptance as a second independent solution, not integration, full verification or
external CI. Direction A is selected for integration because its 195-line proof is slightly shorter
than B's 207-line alternative; they are not stacked. No full verifier, push, PR, issue, comment or
publication is claimed. Accepted at 2026-12-23T06:34:18Z.
