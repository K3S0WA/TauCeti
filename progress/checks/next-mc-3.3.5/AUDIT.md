# MC §3.3.5 launch-readiness audit — 2026-12-24

## Canonical statement and local dependencies

- Fetched TauCetiRoadmap `origin/main` is `721a307d2d76e4b95b1e4b4f0e49d4be730de5fa`; its
  statement, canonical two-homotopy-cocartesian-square route and Needs are unchanged.
- Fetched TauCeti `tauceti/main` is `4cab27443e99d25fbc06aed4485251807c6ffd71`; it has no
  `ModelCategory/CofibrantSpanGluing.lean` or `ModelCategory/FibrantCospanGluing.lean`.
- Accepted local §1.1.4, §3.1.2, §3.2.7 and §3.3.2 APIs are present. The one-sided assumptions and
  actual pushout/pullback weak-equivalence conclusions remain mandatory.

## Live ownership and duplicate searches

Raw public API responses are in `api/`; searches have `incomplete_results=false`.

- Exact open TauCeti PR search for `"ModelCategories" "3.3.5"`: **0**.
- TauCetiRoadmap Intention search for `"ModelCategories" "3.3.5"`: only this programme's open
  #7256, assigned to `K3S0WA`, whose body explicitly lists the target.
- #66083 is now **closed/merged**, closed at `2026-12-24T18:08:24Z` with title
  `[Merged by Bors] - feat: the gluing lemma for weak homotopy equivalences of simplicial sets`.
  Its 16 current files contain **zero ModelCategory paths**. Its body says the general model-
  category forms belong to §3.3.2 and §3.3.5 but are not supplied by that PR. It is therefore a
  merged simplicial-set specialization, not an open collision or a dependency for this target.

This is a bounded audit, not CI or reviewer approval. Do not start until `smy1vhj7g` has finished
and its accepted heads are backed up; refresh upstream and PR state again at launch.

## Launch refresh — 2026-12-24T19:27:47Z

- `smy1vhj7g` ended solved with two accepted proofs; A is integrated and both heads are backed up.
- Roadmap `origin/main` is now `721a307d2d76e4b95b1e4b4f0e49d4be730de5fa`; there is no diff in
  `ModelCategories/README.md` from `51b99d60fd`, so the target statement, route and Needs are
  unchanged. TauCeti `tauceti/main` remains `4cab27443e99d25fbc06aed4485251807c6ffd71`.
- The exact open PR search again returned **0**, and the Intention search returned only #7256,
  open and assigned to `K3S0WA`. Raw responses were replaced after validation in `api/`.
- #66083 remains a merged simplicial-set specialization with zero ModelCategory paths and an
  explicit disclaimer of the general result. It is not a dependency.
