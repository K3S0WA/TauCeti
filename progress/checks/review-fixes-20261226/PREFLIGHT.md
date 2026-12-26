# Review-fix branches — 2026-12-26 third note and section E

Sources: `claude-notes` `86073176f99a0e84232720f9e18f014940741d98` and
`6abcd908ccb30721484e9005538b4375128bf718`, plus the official PR discussion JSON saved
under `.scratch/review-fixes-20261226/`.

Upstream main for both: `8595e2c236b64191c0b6e0b6f8cb527b70c54db9`.

- `pr/sub-projective-spans-r1`, worktree `verify-sub-projective-spans-r1`: starts from
  `98f0f83024d6a36460a2eac5121180ab3f15aa0b`, whose parents are the immutable original
  `8eb159db4aa3ea2392dbb8847a31727a6e5e51af` and upstream main. Assigned to `smy4eerx2` m1
  for TauCeti#70398, with the nine-point repair list from section A and all PR threads.
- `pr/sub-morse-triad-r1`, worktree `verify-sub-morse-triad-r1`: starts from
  `ed2608ce0d7269125be64b0848b5d3775758aec5`, whose parents are the immutable original
  `06951e00d82b1d39231d1a8353c6e9400e7a7e3e` and upstream main. Assigned to `smy4eerx2` m2
  for TauCeti#70404, with the eight-point repair list and the explicit compactness conflict
  resolution. Collars and gluing stay off limits.

Both branches merged upstream cleanly. Each member must commit its repair and run changed-module
`--wfail` build, exact-base lint, native axiom audit, warning-fatal source replays and an
ordinary-import consumer on the exact head. The coordinator independently checks and records
SUBMISSIONS and the bundle. Claude pushes; this coordinator does not.

MC §5.1.3 is reopened for strict images, so MC §6.1.3 is not startable. MC §4.2.3 `smy4cckvx`
continues separately. The two review repairs are the only new work launched by this checkpoint.
