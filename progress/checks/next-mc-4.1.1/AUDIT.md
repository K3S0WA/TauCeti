# MC §4.1.1 launch-readiness audit — 2026-12-25

## Canonical statement and dependencies

- Fetched TauCetiRoadmap `origin/main` is `66626b19b0dd0aeaee7f74f4e68da709c6ed1dd1`; the full
  definitions and combinatorial-implies-accessible theorem are unchanged.
- `Suggested.lean` fixes `IsAccessibleModel C` with local presentability and existential accessible
  functorial factorizations for both WFS classes. `MorphismProperty.IsAccessibleWFS` and
  `isAccessibleWFS_of_isSmall` already exist locally.
- Upstream TauCeti `4cab27443e99d25fbc06aed4485251807c6ffd71` has no corresponding accessible-
  model implementation. WFS §3.2.1 and §3.2.2 are statement checked on the integration branch.

## Live ownership and duplicate searches

Raw public API responses are in `api/`; every search has `incomplete_results=false`.

- Exact open TauCeti PR search for `"ModelCategories" "4.1.1"`: **0**.
- Open PR search for `"IsAccessibleModel" "cofibrantly generated"`: **0**.
- Intention search for `"ModelCategories" "4.1.1"`: #7256 (ours) and #8241. #8241's §4.1.1 is a
  Reedy pair in Part ReedyCategories, not the accessible model categories target in Part
  ModelCategories. ReedyCategories remains excluded as assigned to `fNeugebauer`.
- Claim #7256 covers the target. AL §3.2.1 and §3.2.2 remain held: #67588 is merged but #67569 is
  still open. Student-project #285 rows remain off limits.

This is a bounded launch audit, not CI or reviewer approval. Reuse preserved worktrees after the
finished-output cleanup; refresh upstream/PR state again before submission.
