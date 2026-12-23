# ModelCategories §2.1.4 Direction A — coordinator acceptance

Accepted `ab40326eca34d1e077351b4e32d44582c0cda104` on
`pr/quillen-fibrant-characterization`, based on `97de7451744906b74a4b7816253f0fb46829d16d`.
The exact two-file, 195-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/QuillenFibrant.lean`, 105 lines, SHA-256
  `0bde6d1b5597cf040b269639c33388f6aceebdd759998b80c74eadb54f679622`;
- `TauCeti/AlgebraicTopology/ModelCategory/QuillenFibrantConsumer.lean`, 90 lines, SHA-256
  `eeac1e610368c0effc21dad20a203548c9d36d5bf9c07f62f6973b1ef7df0ef6`.

## Statement and mathematical review

The helper resolves the target into a fibrant object, factors the composite, uses the restricted
lifting hypotheses and `RetractArrow.ofLeftLiftingProperty`, and concludes weak equivalence by
retract closure and two-out-of-three. Adjoint lifting then gives trivial-cofibration preservation;
the accepted equivalences separate full and trivial fibration preservation and yield
`IsRightQuillen G`. This is a genuine replacement/lifting proof, not a restatement of §2.1.1.

The final statement is exactly `adj.IsQuillen` iff `F` preserves cofibrations and `G.map p` is a
fibration whenever `p : X ⟶ Y` is a fibration with **both** `X` and `Y` fibrant. No properness,
functorial-factorization, accessibility or stronger preservation premise appears. The identity
consumer applies both implications on the genuine cochain model category without assumed
preservation instances.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 44 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,438-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- The independent exact statement elaboration and all eight principal axiom reports passed; the
  reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- Native LocalAxioms checked **17 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **17 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and declaration-level
  forbidden-construct scan all passed. Maximum declaration span is 18 and widths are at most 98.
- The coordinator replay ran foreground for about three minutes after a background promise;
  MISTAKES.md entry 234 records that workflow error.

This is local acceptance, not integration, full verification or external CI. Direction B remains
active on its independent left-adjoint route. No full verifier, push, PR, issue, comment or
publication is claimed. Accepted at 2026-12-23T06:26:19Z.
