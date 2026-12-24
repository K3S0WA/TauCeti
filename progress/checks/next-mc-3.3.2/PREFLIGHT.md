# MC §3.3.2 preflight — left properness on cofibrant objects

- **Target.** Prove all three conclusions of ModelCategories §3.3.2 in an arbitrary model category:
  a weak equivalence between cofibrant objects pushed out along a cofibration remains a weak
  equivalence; every pushout square of a map between cofibrant objects along a cofibration is
  homotopy cocartesian; and a model category whose objects are all cofibrant is left proper.
  (Cisinski, Prop. 2.3.27, Cor. 2.3.28; HTT, Prop. A.2.4.2.)
- **Full scope.** Keep the arbitrary model category, both cofibrant endpoints of the weak
  equivalence, the cofibration along which it is pushed out, and the actual pushout square. The
  second statement is not merely the first with extra words: factor an arbitrary map between
  cofibrant objects as a cofibration followed by a weak equivalence, prove both pushout squares
  homotopy cocartesian, and combine them by the actual rectangle pasting law from §3.2.4. Do not
  use §3.3.3 or the one-sided gluing theorem of §3.3.5 to close the target circularly.
- **Canonical dependencies.** Use accepted MC §1.1.1 Brown preservation, §1.1.2 derived functors,
  §1.1.4 detection of weak equivalences, §2.1.2 the Quillen adjunction `Under.mapPushoutAdj x`,
  §2.1.3 its derived adjunction, §3.2.3 cofibrant pushouts, and §3.2.4 parallel weak equivalences,
  cancellation and pasting. Mathlib supplies `BifibrantObject.toHoCat`; upstream `Proper.lean`
  supplies `IsLeftProper` and `isLeftProper_iff`.
- **Direction A.** Worktree `verify-cofibrant-pushout`, branch `pr/cofibrant-pushout`: implement
  Cisinski's change-of-base proof. For `x : X ⟶ X'`, identify pushout along `x` with the left
  adjoint of `Under.map x`; use its derived adjunction, the derived unit on cofibrant under-objects,
  conservativity of `Ho(Under.map x)` through bifibrant resolutions, and Brown's lemma for the
  functor sending `x` to this homotopy change-of-base functor. Track the enlarged category universe
  and isomorphism-versus-equivalence statement explicitly. Finish by factoring and pasting.
- **Direction B.** Worktree `verify-cofibrant-pushout-alt`, branch `al/cofibrant-pushout`: an
  independent direct-localization/Brown construction. Prove the needed homotopy change-of-base
  equivalence directly from explicit bifibrant under-object resolutions and the under-category
  pushout/unit computation, without packaging Direction A's canonical `Adjunction.derived` route.
  The same full weak-equivalence, homotopy-cocartesian-pasting and all-objects-cofibrant conclusions
  are required. Do not substitute the simplicial-set-specific theorem from #66083 or the later
  one-sided span-gluing result.
- **Consumers.** Ordinary-import consumers must include a nontrivial explicit pushout of a weak
  equivalence between cofibrant objects, an arbitrary map factored into the two-square pasting,
  and an all-objects-cofibrant `IsLeftProper` instance or theorem. Include identity/initial
  witnesses for non-vacuity, but do not make the main result identity-only or simplicial-set-only.
- **Size plan.** Separate the under-category derived-equivalence infrastructure from the final
  properness and pasting theorems. Reuse `DerivedAdjunction`, `Quillen`, `Brown`,
  `HomotopyCocartesianPushout` and `HomotopyCocartesianPasting` rather than duplicating them.
  Each new file stays below 1,250 lines, each declaration at most 50 conservative lines, and the
  complete change below 3,000 added lines; split independent pieces before proof work if necessary.
  No stacked contribution or copied helper branch.
- **Base.** Record the exact `programme` head at launch, after accepted MC §3.2.6 and §3.2.7 work
  has been dealt with in roadmap order. Dependency inspection used `2bd0408eb7d810cbeb9f085accc46cedb067bc5d`.
  Pins: Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Readiness audit.** Canonical roadmap `828ae0f6440c119bb75afe6ee12bf775684b62a9` preserves the
  statement and Cisinski route. Upstream Tau Ceti `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` has
  only the generic properness definitions, not these theorems. Live #7256 explicitly covers §3.3.2.
  Exact-target search returns only #66083, whose 16 current files have no ModelCategory path and
  whose body expressly disclaims the general model-category result. `IsLeftProper` search is zero;
  broader keyword hits are unrelated. See `AUDIT.md` and `api/`; refresh at launch.
- **Launch constraint.** Do not allocate another two-member run while `smy18c875` is active or
  before MC §3.2.7 has launched under the current roadmap order. Launch with exactly two
  `moonshotai/kimi-k3.1-pro` members, 400 steps each and 720 minutes when the slot is free.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual `long_lines.py`; exact-base scoped lint; native LocalAxioms; ordinary-import public
  signatures/principal axioms (only propext, Classical.choice and Quot.sound); focused `isModule`;
  conservative spans at most 50 and new files below 1,250 lines. Record `df` before every build,
  with 15 GiB to start and the 10 GiB floor. No full verifier, push, PR, issue or comment in member
  tasks. Coordinator acceptance requires independent replay and statement audit.
- **Successor.** Recompute every dependent waiting label, especially MC §3.3.4 and §3.3.5, then
  take MC §3.3.3 and recompute §3.3.4 again. Keep the two-hour reminder and safety bundle current.
