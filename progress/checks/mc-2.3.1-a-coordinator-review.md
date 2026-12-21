# Coordinator review — ModelCategories §2.3.1, Direction A

Accepted locally on 2026-12-21 as a complete direct proof and selected for delivery. Branch
`pr/homotopy-extension`, commit `6ce10111f39209fed040a9d43501b5df6ad69d0f`, base
`02914fb202af6e52004f565026b67287c163bdb3`, final tree
`986eb686db7b32f7292f7fa447f783efb91a36d1`. The two new modules are the 115-line
`HomotopyExtension.lean` and 43-line meaningful public consumer. Main SHA-256 is
`5ff6272b6386a9dbe23b6297de63b58f56f7a627e7174d3346bf1e6d41d03755`; consumer SHA-256 is
`2de790f554d33a6a39661b6f4729927cc4410059ac383ec4f550c01728e3e911`.

For any localization `L` at weak equivalences, the forward theorem uses right-class bijectivity,
a good path object and right-homotopy extension to return an ordinary `g` with `L.map g = h` and
exact `i ≫ g = f`. The dual independently uses left-class bijectivity, a good cylinder and
covering homotopy to return `L.map g = h` and exact `g ≫ p = f`. The two strict helper lemmas are
also exposed. No opposite-category shortcut or additional premise appears.

Independent hash-pinned warning-fatal replay and copied main/consumer compilation passed at rc2.
Selected named build of both modules passed **1904 jobs**. All four principal axiom reports contain
only `propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh coordinator
artifacts checked both changed modules, **8 declarations total with zero violations**. Evidence:
`mc-2.3.1-a-coordinator-{replay,consumer,axioms,hashes}.log`.

The isolated full verifier passed all six stages: cache-mathlib 6s, cache-tauceti 11s, build 158s,
test 48s and lint 385s. Receipt `6ce10111f392-20261221T201645-ml_6_zap`, archived as
`mc-2.3.1-a-full-receipt.json`, has `ok=true`, `complete=true`, `dirty=false`, exact
head/base/files, and correctly checks the consumer with 0 declarations and main with 8. All 79,138
modules opted into the module system. This is complete local verification, not external CI.

Before that run, only the completed §1.2.2 full build was removed after archiving its target
artifacts; see `homotopy-extension-a-full-verify-cleanup.log`. The valid §1.2.2 receipt and source
remain intact.

B's opposite-category proof remains a local alternative. A was selected for its smaller direct API
surface and independent cylinder proof of the dual. The same-path candidates must not be stacked.
The public fork API returned 404 for A, so no public branch, PR or SUBMISSIONS entry is claimed.
