# Stage 1 recovery state — 2026-12-17T11:07:47+00:00

## Active Smith run and unvalidated drafts

Run `smxrfwxxq` is active. Drafts are copied under `stage1/MC-4.2.2/`; they may contain unfinished
proofs and have NOT been adjudicated. Nothing on `wip` counts as proved.

- d1 (`m1/Smith.lean`): direct Beke modified small-object route. A possible implementation uses
  non-functorial `SmallObject.SuccStruct`, choose dense J-interpolants and stage-dependent cells.
- d2 was abandoned: HTT accessibility/cardinality selection needs W accessible, which does not
  follow from SolutionSetConditionAt in ZFC (Beke Remark 1.16).
- d3 (`m2/Smith.lean`, 139 lines at backup): bypasses Beke Lemma 1.8. Per-square density gives
  `W ⊓ J.rlp ≤ I.rlp` by interpolation/lifting; the recognition retract lemma then gives
  `W ⊓ I.rlp.llp ≤ J.rlp.llp` using ordinary J-SOA. The shared unresolved step is the coproduct part
  of `J.rlp.llp ≤ I.rlp.llp ⊓ W` (weak saturation under coproducts/pushouts/transfinite/retracts).
- d1 also found that ordinary downstream public import hides the body of SolutionSetConditionAt and
  `import all` exposes it. Do not treat this as a statement change. MC §4.2.1 needs a public
  elimination/factorization lemma, added in a new commit after the run so users need no import-all.

## Verified prior batch

WFS §1.1.1, MC §2.1.1, WFS §2.1.1 (local NOT FOR SUBMISSION), WFS §2.1.2 and MC §4.2.1 are built,
independently statement checked and covered by complete passing verify receipt
`7d2d391bb5d6-20261217T104246-ogci9svw/receipt.json`. That verifier cannot cover the newly found
module-system downstream API issue; record the API repair separately rather than claiming the old
receipt validates it.

## Next actions

1. Judge any Smith submission against the exact Suggested.lean theorem and Beke's direct lifting
   equations. Check the weak-saturation/coprod step and fibration formula explicitly.
2. Recover backups at least hourly. Rebuild only when no run is active. Do not merge upstream during
   an active run. No steering branch has appeared.
3. When Smith is accepted, repair MC §4.2.1 API in its own commit, rerun statement interpretation
   and full isolated verification for all current changes, then finish Stage 1 and cancel reminders.
