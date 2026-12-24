# MC §3.3.2 launch-readiness audit — 2026-12-24T10:46Z

## Canonical statement and local dependencies

- Fetched TauCetiRoadmap `origin/main` is `40b2068b7b85f1a662c780d9c6376260e4a35aa9`.
  ModelCategories README lines 407–428 contain the full statement, Cisinski's under-category
  derived-adjunction route and the factor-and-paste argument; there is no diff from roadmap
  `b3fb53d6c654dd08d86a3be2cecbe418e5661c05` in this target file.
- Fetched TauCeti `tauceti/main` remains `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92`.
  `TauCeti/AlgebraicTopology/ModelCategory/Proper.lean` supplies `IsLeftProper`,
  `isLeftProper_iff`, opposite duality and Over/Under instances, but no target theorem for
  cofibrant objects. No homotopy-cocartesian target file is present upstream.
- Local accepted dependencies are present: Brown (`15edc81977`/`1c91698f5b`), Quillen closure
  (`26ed319567`), derived adjunction (`51075ac3bd`/`b72095db82`), cofibrant pushouts
  (`043cf55ef7`) and parallel equivalences/pasting (`43553d81f0`). `Quillen.lean` has the actual
  `Under.mapPushoutAdj x` Quillen instance; `DerivedAdjunction.lean` has the derived-pair API.
- At pinned Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, exact ModelCategory searches
  found no general left-properness or homotopy-cocartesian target implementation. The required
  `BifibrantObject.toHoCat` localization and bifibrant-resolution API is present.

## Live ownership and duplicate searches

Raw public GitHub API responses are in `api/`; every search reported `incomplete_results=false`.

- TauCetiRoadmap#7256 is open, assigned to `K3S0WA`, updated `2026-12-24T08:28:14Z`, and its body
  explicitly lists Part ModelCategories §3.3.2 under **Next, in progress**. The Intention search
  returns only this programme claim.
- Exact open TauCeti PR search for `"ModelCategories" "3.3.2"`: **1**, #66083. Its current file
  list has 16 files and **zero ModelCategory paths**. Its body explicitly says the general forms
  belong to ModelCategories §3.3.2 and §3.3.5 but are **not** supplied by that PR because main has
  no corresponding model structure on simplicial sets. It is therefore a related specialization,
  not a duplicate implementation or a usable dependency for this target.
- Open PR search for `"IsLeftProper"`: **0**.
- Open PR search for `"left proper"`: **6**, #66083 and five unrelated algebraic-geometry,
  Temperley–Lieb, operator-theory and number-theory PRs. None presents a general model-category
  implementation in its title or roadmap description; the exact-target and `IsLeftProper` searches
  above remain the collision-relevant checks.
- Open PR search for `"homotopy cocartesian"`: **3**, #64953, #66660 and #67302, all concerning
  quasicategorical/monoidal constructions rather than ModelCategories §3.3.2.

This is a bounded launch-readiness audit, not a proof that unindexed code cannot overlap and not
CI or reviewer approval. Refresh upstream main and open PRs at launch and before submission.

## Launch refresh — 2026-12-24T14:25Z

- Exact base is `f5ddb38480477ba8d4b894082fe44da182b3281f`, including integrated MC §3.2.7.
- Roadmap `40b2068b7b85f1a662c780d9c6376260e4a35aa9` leaves the statement and proof route
  unchanged. Upstream TauCeti remains `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` with only
  generic properness.
- The live claim still names §3.3.2. The only exact-target PR hit remains #66083; its refreshed
  file list again contains 16 files and no ModelCategory path, and its body still expressly
  disclaims the general model-category theorem. The raw files in `api/` were refreshed.
- `smy1gghzg` ended solved with two accepted §3.2.7 proofs. No competing run is active.
