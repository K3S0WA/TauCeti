# MC §3.2.7 preflight — homotopy-cartesian squares and fibrant cospans

- **Target.** Prove every clause of ModelCategories §3.2.7: fibrant pullback squares whose maps
  are fibrations are homotopy cartesian; homotopy-cartesianness is invariant under transpose;
  squares with two parallel weak equivalences are homotopy cartesian; the two weak-equivalence
  cancellation statements; the terminal-corner pasting law in both directions; invariance under
  levelwise weak equivalence of squares; and the dual gluing theorem for maps of fibrant cospans
  whose legs are fibrations. (Cisinski, Def. 2.3.22, Props 2.3.25–2.3.26, Cor. 2.3.17, dualized.)
- **Full scope.** Use the actual `IsHomotopyCartesian` definition through the left-opposite cone,
  not the unrelated topological predicate of the same name. Keep all object-fibrancy and leg-fibration
  hypotheses. The pasting statement must concern the actual composite rectangle and identify the
  square containing its terminal corner correctly. The cospan theorem must conclude weak equivalence
  of the actual induced limit morphism (`lim.map` or its explicitly identified pullback map), not
  merely a homotopy-limit assertion or a restatement of the span theorem.
- **Dependencies.** Reuse integrated MC §3.2.2 (`HomotopySquare` and its genuine opposite-localization
  equivalence), §3.2.3 (cofibrant pushouts and weak-equivalence invariance), §3.2.4 (parallel weak
  equivalences, cancellation and rectangle pasting), and §3.2.5 (cofibrant-span gluing), together
  with §3.1.2 as needed. Mathlib supplies `ModelCategory Cᵒᵖ`. Do not assume an injective model
  structure on cospans, and do not use MC §3.3.2–§3.3.4 or later properness results.
- **Direction A.** Worktree `verify-homotopy-cartesian`, branch `pr/homotopy-cartesian`: direct
  opposite-category transport. Develop the needed `op`/`unop` lemmas for squares, rectangles,
  cospans, fibrations, weak equivalences and chosen limits; derive each result from the accepted
  cocartesian/span theorem through `isHomotopyCartesian_op_iff` and its converse. Prove the actual
  induced-limit-map identification rather than hiding it in a definitional-equality assertion.
- **Direction B.** Worktree `verify-homotopy-cartesian-alt`, branch `al/homotopy-cartesian`:
  independent homotopy-limit/cospan route. Construct fibrant pullback resolutions and use the
  right-Quillen limit/constant adjunction and cone-composition arguments to prove the same full
  statements directly. Do not simply call Direction A's dualized theorems or replace the required
  rectangle and `lim.map` conclusions by definitions.
- **Consumers.** Ordinary-import consumers must include a non-vacuous identity or terminal fibrant
  pullback square, a transpose round trip, an actual levelwise weak-equivalence comparison of
  squares, and a cospan comparison with explicit fibrancy/fibration data. A definition-only or
  initial/terminal consumer without the required hypotheses is insufficient by itself.
- **Size plan.** Reuse the existing opposite-localization API rather than duplicating the large
  cocartesian development. Split reusable opposite-square/cospan infrastructure from the final
  theorems if needed. Each new file stays below 1,250 lines, each declaration at most 50 conservative
  lines, and the complete change stays below 3,000 added lines; split independent pieces before
  proof work if that bound cannot be met. No stacked contribution or copied helper branch.
- **Base.** `8b1166b32e28407fae29e1a4ffc22de989b47a20`, including every accepted dependency
  through MC §3.2.5. `smy18c875` exhausted both 400-step budgets without a solution, so there is no
  MC §3.2.6 integration to include; its WIP is preserved separately on `pr/transfinite-projective`
  and `al/transfinite-projective`. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Readiness audit.** Canonical roadmap `b3fb53d6c654dd08d86a3be2cecbe418e5661c05` leaves the
  statement unchanged. Upstream Tau Ceti `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` has no target
  implementation. Live claim TauCetiRoadmap#7256, assigned to K3S0WA and updated 2026-12-24T08:28:14Z,
  explicitly covers §3.2.7. Exact-target PR search is zero; broader hits #67129, #66811 and #59123
  have no ModelCategory file in their current file lists. See `AUDIT.md` and `api/`; refresh the
  upstream and open-PR audit at actual launch.
- **Launch constraint.** `smy18c875` ended exhausted with no accepted result, releasing the shared
  VM slot. Do not restart that unsuccessful approach. Launch this independent target with exactly
  two `moonshotai/kimi-k3.1-pro` members, 400 steps each and 720 minutes.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual `long_lines.py`; exact-base scoped lint; native LocalAxioms; ordinary-import public
  signatures/principal axioms (only propext, Classical.choice and Quot.sound); focused `isModule`;
  conservative spans at most 50 and new files below 1,250 lines. Record `df` before every build,
  with 15 GiB to start and the 10 GiB floor. No full verifier, push, PR, issue or comment in the
  member tasks. Coordinator acceptance requires independent replay and statement audit.
- **Successor.** Recompute every dependent waiting label, especially MC §3.3.4, then follow the
  programme order: MC §3.3.2 and §3.3.3, recomputing §3.3.4 again after both. Keep the two-hour
  reminder alive and refresh the safety bundle after acceptance.
