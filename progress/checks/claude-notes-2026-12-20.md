# Primary notes reviewed 2026-12-20

Fork `claude-notes` fetched at `379411393567bdea7401e78741461d95b57c9a6f`. The file is `NOTES.md`
(on that branch, show as `git show omm/claude-notes:NOTES.md`). Main relevant effects for separate work:

- #61541 is recorded by the notes as merged upstream on 2026-12-20T02:13Z. Prepare Smith separately
  from newest main, importing (never copying) upstream Recognition. Confirm the current actual main
  ref before choosing that branch.
- Review round 1 requests `pr/quillen-adjunctions-r1` as a NEW branch on 54d9c065e3, full verify,
  quality block and receipt. The old `pr/quillen-adjunctions` must not be modified.
- `pr/accessible-limits` is not submittable: `Presentable/Pi.lean` duplicates Mathlib Pi API, and
  `OrdinalChains.lean` combines existing Mathlib lemmas. It may be rebuilt separately; current
  `pr/accessibility-completeness` does not import or modify those problems.
- Fold llp/rlp monotonicity into a WFS consumer rather than a separate wrapper submission.
- AL §7.1.3 is outside TauCetiRoadmap#7256. Working on it is permitted, but SUBMISSIONS.md must say
  this to allow the later claim audit. No PR, issue or review comment was written by this reading.
