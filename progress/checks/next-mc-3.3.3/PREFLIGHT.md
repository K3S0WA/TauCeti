# MC §3.3.3 preflight — pushouts along cofibrations in a left proper model category

- **Target.** In any left proper model category, prove that every actual pushout square with one
  leg a cofibration is homotopy cocartesian. (HTT, Prop. A.2.4.4.) Preserve the arbitrary objects,
  maps and pushout witness; do not assume the other leg is a weak equivalence or all objects are
  cofibrant.
- **Dependencies.** Use accepted MC §3.1.2, §3.2.3's genuine localized-square characterization
  through cofibrant pushouts, §3.2.4's levelwise comparison and actual rectangle pasting, and the
  upstream `IsLeftProper.weakEquivalence_of_isPushout` from §3.3.1. Do not use §3.3.2, §3.3.4,
  §3.3.5 or any later one-sided gluing theorem to close the goal circularly.
- **Direction A.** Worktree `verify-left-proper-pushout`, branch `pr/left-proper-pushout`: direct
  projective-span resolution. Resolve the span underlying the square to a projectively cofibrant
  span/pushout, identify the resolved square by levelwise weak equivalence, and use left properness
  plus the genuine localized-square isomorphism characterization to conclude that the original
  pushout square is homotopy cocartesian. Prove every identification with the actual pushout maps.
- **Direction B.** Worktree `verify-left-proper-pushout-alt`, branch `al/left-proper-pushout`:
  independent factor-and-paste proof. Decompose the square into a cofibrant-pushout part and a part
  whose parallel maps are weak equivalences supplied by left properness, then apply the actual
  §3.2.4 rectangle pasting law and levelwise invariance. Do not simply call Direction A's
  resolution theorem or assert a definition-only result.
- **Consumers.** Ordinary-import consumers must include a non-vacuous explicit pushout with a
  cofibration leg, an identity/initial pushout where useful, and a square-level comparison that
  exercises left properness. The theorem must conclude `IsHomotopyCocartesian` for the actual input
  square, not merely that a pushout map is a weak equivalence.
- **Size plan.** Reuse the resolution and pasting APIs rather than duplicating them. Keep the core
  proof and consumers in small modules; each new file stays below 1,250 lines, each declaration at
  most 50 conservative lines, and the complete change below 3,000 added lines. No stacked
  contribution or copied helper branch.
- **Base.** Record the exact `programme` head at launch after MC §3.3.2 has been dealt with in
  roadmap order. Dependency inspection used `6b49e7458e33d4a33fdc06b2bdea7835d2c84bf3`. Pins:
  Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Readiness audit.** Canonical roadmap `ddf6596263ccaea374c742097b04192729ebff5a` preserves the
  statement. Upstream TauCeti `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` supplies only generic
  properness, not this theorem. Live #7256 explicitly covers §3.3.3. The 2026-12-24T16:19Z refresh
  again returned zero exact-target and proper/homotopy-cocartesian PRs; the only Intention hit is
  this programme's #7256. See `AUDIT.md` and `api/`.
- **Launch constraint.** `smy1nnal4` ended solved with both §3.3.2 directions accepted, releasing
  the shared slot. Launch now with exactly two `moonshotai/kimi-k3.1-pro` members, 400 steps each
  and 720 minutes. Record the exact post-acceptance `programme` head in the launch log and task.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; warning-fatal source replays;
  actual `long_lines.py`; exact-base scoped lint; native LocalAxioms; ordinary-import signatures and
  principal axioms limited to propext, Classical.choice and Quot.sound; focused `isModule`;
  conservative spans at most 50 and new files below 1,250 lines. Record `df` before every build,
  with 15 GiB to start and the 10 GiB floor. No full verifier, push, PR, issue or comment in member
  tasks. Coordinator acceptance requires independent replay and statement audit.
- **Successor.** Recompute every dependent waiting label, especially §3.3.4 now that §3.2.7 is
  accepted and §3.3.1 is upstream, then take §3.3.4. Keep §3.3.5 gated on §3.3.2, the two-hour
  reminder alive, and the safety bundle current.
