# MC §3.3.4 launch-readiness audit — 2026-12-24

## Canonical statement and dependencies

- Fetched TauCetiRoadmap `origin/main` is `35142669f7ace3659b01b2e7e985dc85d41e90d0`; its
  §3.3.4 statement requires both the arbitrary-model-category fibrant-pullback result and the
  right-proper actual-square result, with Needs §3.2.7 and §3.3.1–§3.3.3.
- Fetched TauCeti `tauceti/main` is `4cab27443e99d25fbc06aed4485251807c6ffd71`.
  `ModelCategory/Proper.lean` supplies `IsRightProper`, `isRightProper_iff`, opposite instances,
  and `IsRightProper.weakEquivalence_of_isPullback`, but no general homotopy-cartesian target
  theorem or target file.
- Accepted local dependencies are present: §3.2.7 A/B actual homotopy-cartesian and cospan APIs;
  §3.3.2 B integrated; §3.3.3 A integrated with both cofibration-leg forms. No stacked PR is
  proposed by this local proof work.

## Live ownership and duplicate searches

Raw public GitHub API responses are in `api/`; every search has `incomplete_results=false`.

- Exact open TauCeti PR search for `"ModelCategories" "3.3.4"`: **0**.
- Open PR search for `"homotopy cartesian" "proper"`: **1**, #59123,
  `feat: compare the straightening simplices with standard simplices`. Its title and target area
  are unrelated to ModelCategories §3.3.4; the exact-target search remains zero.
- TauCetiRoadmap Intention search for `"ModelCategories" "3.3.4"`: only this programme's open
  #7256, assigned to `K3S0WA`, whose body lists the target. The second 2026-12-24 note also
  explicitly confirms coverage of §3.3.4 and §3.3.5.

This is a bounded launch audit, not CI, reviewer approval, or a proof that unindexed code cannot
overlap. Refresh again before submission. `smy1ruehy` has ended solved, releasing the shared slot.
