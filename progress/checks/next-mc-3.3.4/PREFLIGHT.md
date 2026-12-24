# MC §3.3.4 preflight — fibrant pullbacks and right properness

- **Full target.** In an arbitrary model category, prove that the pullback of a weak equivalence
  between fibrant objects along a fibration is a weak equivalence and that the actual square is
  homotopy cartesian. In a right proper model category, prove every actual pullback square with a
  designated fibration leg is homotopy cartesian. Preserve arbitrary objects/maps, the actual
  `IsPullback` witness, both fibrant endpoints in the first statement, and arbitrary object/cospan
  localizations. Do not add cofibrancy, a weak-equivalence premise on the other leg, or a chosen
  identity square.
- **Dependencies.** Use accepted MC §3.2.7's actual `IsHomotopyCartesian`, levelwise comparison,
  cancellation/pasting and cospan-gluing APIs; upstream §3.3.1's `IsRightProper` and
  `IsRightProper.weakEquivalence_of_isPullback`; and accepted §3.3.2–§3.3.3 for the dual argument.
  Do not use §3.3.5 or any later gluing result to close the target.
- **Direction A.** Worktree `verify-left-proper-pushout`, new branch `pr/fibrant-pullback` after the
  accepted §3.3.3 branch has been backed up: direct opposite-category transport. Convert actual
  pullbacks to pushouts in `Cᵒᵖ`, use accepted §3.3.2–§3.3.3 and the actual left-opposite-cone
  `IsHomotopyCartesian` API, and transport the conclusions back without casts that change the
  square. Cover the other fibration leg by transpose.
- **Direction B.** Worktree `verify-left-proper-pushout-alt`, new branch `al/fibrant-pullback`:
  independent direct derived-limit/injective-cospan proof. Resolve the cospan underlying the actual
  square, use right properness and actual pullback pasting to identify the comparison, and conclude
  through the genuine localized-square/derived-limit characterization. A dual factor-and-paste
  finish is allowed, but do not simply call Direction A's opposite theorem or return only a weak
  pullback map.
- **Consumers.** Ordinary-import consumers must include an explicit chosen pullback of arbitrary
  maps with a fibration leg, the first statement's weak equivalence and actual homotopy-cartesian
  conclusions, the other-leg orientation, and an identity/terminal non-vacuity witness. Include a
  full-resolution comparison where that is the public construction.
- **Size plan.** Reuse the opposite and direct derived-limit APIs rather than duplicating them.
  Keep the core proof and consumers in small modules; new files below 1,250 lines, declarations at
  most 50 conservative lines, total below 3,000 added lines. No stacked contribution or copied
  helper branch.
- **Base.** Record the exact post-§3.3.3 `programme` head in the launch log and task. Pins remain
  Lean 4.38.0-rc2 and Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`; read the checkout's
  `lean-toolchain` rather than assuming another pin.
- **Readiness audit.** Canonical roadmap `35142669f7ace3659b01b2e7e985dc85d41e90d0` preserves the
  statement and Needs. Upstream TauCeti `4cab27443e99d25fbc06aed4485251807c6ffd71` supplies
  generic properness and opposite instances, not this theorem. Exact-target PR search is zero;
  the broader proper/homotopy-cartesian hit #59123 is about straightening simplices, not this
  model-category result. Live #7256 covers the target. See `AUDIT.md` and `api/`.
- **Launch constraint.** `smy1ruehy` ended solved with both directions accepted. Reuse the two
  accepted, backed-up worktrees sequentially so no new source checkout is allocated. Launch with
  exactly two `moonshotai/kimi-k3.1-pro` members, 400 steps each and 720 minutes.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual `long_lines.py`; exact-base lint; native LocalAxioms; ordinary-import principal
  signatures/axioms limited to propext, Classical.choice and Quot.sound; focused `isModule`;
  conservative spans and actual consumers. Record `df` before every build/replay, 15 GiB start/10
  floor. No full verifier, push, PR, issue or comment in member tasks. Coordinator acceptance
  requires independent statement audit and replay.
- **Successor.** Take MC §3.3.5, then resume MC §3.2.6 from Direction B using
  `checks/mc-3.2.6-resume-plan.md`. Keep the two-hour reminder and safety bundle current.
