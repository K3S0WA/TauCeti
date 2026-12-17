# Stage 2 prerequisite and Smith recovery — 2026-12-17T14:24:09+00:00

## Coproduct accepted; Smith still active

- `stage2/prerequisites/CoproductSaturation.lean` and REVIEW/Verification files hold the accepted
  polished module. Public theorem `isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`
  and public helper `colimMap_mem_of_isIso_of_ne` remain; implementation-only CoproductChain is
  private. Independent warning-clean elaboration, allowed axioms and local/open-PR duplicate scans
  passed. It must receive a separate target commit after `smxrn12e9` finishes; no final build yet.
- Smith direction B (`smxrn12e9/m1`) is still running. No named model structure or exact Smith
  corollary has been accepted. Do not use the old conditional `exists_smithModelData` as a proof.
- Main corrected recognition is merged at `0dcfbf8767`; no edits to its source branch.

## Recovery next steps

1. Read `stage2/prerequisites/REVIEW.md` for exact accepted changes and remaining Q3 declines.
2. When B submits, verify named `@[instance_reducible] def`, all five class-identification lemmas,
   exact fibration formula and short exact existence corollary with small J.
3. Only after exact B acceptance, replace the coproduct file with this accepted candidate, run
   module builds and fresh statement interpretation + full scoped verification. Push `wip` hourly.
