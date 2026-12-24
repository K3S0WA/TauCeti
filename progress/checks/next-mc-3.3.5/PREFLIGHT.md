# MC §3.3.5 preflight — one-sided span and cospan gluing

- **Full target.** Prove both halves of Cisinski Cor. 2.3.29: a map of spans of cofibrant objects,
  with the legs toward one designated side cofibrations and all three components weak equivalences,
  induces a weak equivalence of actual pushouts; dually, a map of cospans of fibrant objects with
  one-sided fibrations and three componentwise weak equivalences induces a weak equivalence of
  actual pullbacks. Preserve the one-sided hypotheses, all three components, arbitrary objects and
  maps, and the actual span/cospan and pushout/pullback comparisons. Do not strengthen to two-sided
  cofibrations/fibrations, properness, Kan complexes or simplicial-set-specific statements.
- **Dependencies.** Use accepted §1.1.4 detection of weak equivalences after localization, §3.1.2
  homotopy-(co)limit cocones, and §3.3.2's actual homotopy-cocartesian pushout theorem; Mathlib's
  opposite model structure for the dual. Accepted §3.2.7's actual cartesian/cospan APIs may support
  the dual. Do not use §3.3.5 itself or substitute #66083's simplicial-set-specific theorem.
- **Direction A.** Reuse `verify-left-proper-pushout` on new branch `pr/span-cospan-gluing` after the
  accepted §3.3.4 branch is backed up: implement the canonical two-homotopy-cocartesian-square
  argument. Both pushout squares are homotopy cocartesian by §3.3.2; compose the second cocone with
  the span map so §3.1.2 exhibits its point as a homotopy colimit of the first span; identify the
  pushout map with the resulting localized isomorphism; apply §1.1.4. Dualize through `Cᵒᵖ` with
  explicit orientations.
- **Direction B.** Reuse `verify-left-proper-pushout-alt` on new branch `al/span-cospan-gluing`:
  independent direct resolution proof. Use projective-span resolutions and actual colimit maps (and
  injective-cospan/derived-limit resolutions for the dual) to construct the weak equivalence directly,
  rather than packaging A's two-square localized-cocone wrapper. Keep the one-sided assumptions and
  actual comparison maps. Do not return only a homotopy-cocartesian/cartesian square statement.
- **Consumers.** Ordinary-import consumers must exercise an explicit non-vacuous span gluing with
  one-sided cofibrations, the dual cospan/pullback gluing with one-sided fibrations, arbitrary actual
  comparisons, and identity/initial or terminal witnesses. The main theorems must conclude
  `WeakEquivalence` of the actual pushout/pullback maps.
- **Size plan.** Reuse accepted homotopy-colimit, resolution and opposite APIs; no copied helper
  branch. New files below 1,250 lines, declarations at most 50 conservative lines, total below
  3,000 added lines. No stacked contribution.
- **Base.** Record the exact post-§3.3.4 `programme` head in the launch log and task. Pins remain
  Lean 4.38.0-rc2 and Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`; read the checkout's
  `lean-toolchain` before building.
- **Readiness audit.** Canonical roadmap `721a307d2d76e4b95b1e4b4f0e49d4be730de5fa` preserves the
  statement, canonical route and Needs. Upstream TauCeti `4cab27443e99d25fbc06aed4485251807c6ffd71`
  has no `ModelCategory/CofibrantSpanGluing.lean` or `FibrantCospanGluing.lean`. Exact open PR
  search is zero. #66083 was merged at 2026-12-24T18:08:24Z; its 16 files contain no ModelCategory
  path and its body expressly disclaims the general model-category §3.3.2/§3.3.5 results. It is
  neither a collision nor a dependency. Live #7256 covers the target. See `AUDIT.md` and `api/`.
- **Launch constraint.** `smy1vhj7g` ended solved with both directions accepted and both heads
  backed up. Reuse its two worktrees sequentially with exactly two `moonshotai/kimi-k3.1-pro`
  members, 400 steps each and 720 minutes. The 2026-12-24T19:22Z launch refresh again returned zero
  exact open-target PRs and only this programme's #7256 Intention.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual `long_lines.py`; exact-base lint; native LocalAxioms; ordinary-import principal
  signatures/axioms limited to propext, Classical.choice and Quot.sound; focused `isModule`;
  conservative spans and actual consumers. Record `df` before every build/replay, 15 GiB start/10
  floor. No full verifier, push, PR, issue or comment in member tasks. Coordinator acceptance
  requires independent statement audit and replay.
- **Successor.** Resume MC §3.2.6 from Direction B `19f8f97619` using
  `checks/mc-3.2.6-resume-plan.md`, with a model-structure-plus-consumer vertical slice first.
