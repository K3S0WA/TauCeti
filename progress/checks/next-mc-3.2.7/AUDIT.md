# MC §3.2.7 launch-readiness audit — 2026-12-24T08:36Z

## Canonical statement and local dependencies

- Fetched TauCetiRoadmap `origin/main` is `b3fb53d6c654dd08d86a3be2cecbe418e5661c05`.
  Its ModelCategories README lines 387–397 are byte-for-byte the statement used here; there is
  no diff from roadmap `6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4` in this target file.
- Fetched TauCeti `tauceti/main` is `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92`.
  It has no `HomotopySquare`, homotopy-cartesian/cospan-gluing target module under ModelCategory;
  its only target-area changes since `acc4df3b149481dc82c441d5709f5221ef8b31c3` are unrelated
  Localization/Bousfield and Localization/Monoidal/Closed modifications.
- The integrated local dependencies are present in commits `e3f82f6644` (§3.2.2),
  `043cf55ef7` (§3.2.3), `43553d81f0` (§3.2.4) and `1a123fab79` (§3.2.5).
  `HomotopySquare.lean` defines homotopy-cartesianness by the actual left-opposite cone and proves
  `isHomotopyCartesian_op_iff`; `HomotopyCocartesianPushout.lean` already proves levelwise
  weak-equivalence invariance and transpose; `HomotopyCocartesianPasting.lean` proves the explicit
  horizontal rectangle law; `CofibrantSpanGluing.lean` concludes weak equivalence of `colim.map`.
- At pinned Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, exact searches found no existing
  model-category `IsHomotopyCartesian`, homotopy-cocartesian, fibrant-cospan or `weakEquivalence_lim_map`
  implementation. `Mathlib.AlgebraicTopology.ModelCategory.Opposite` supplies `ModelCategory Cᵒᵖ`.

## Live ownership and duplicate searches

Raw public GitHub API responses are in `api/`; every search below reported
`incomplete_results=false`.

- TauCetiRoadmap#7256 is open, assigned to `K3S0WA`, updated `2026-12-24T08:28:14Z`, and its body
  explicitly lists Part ModelCategories §3.2.7 under **Next, in progress**. Its latest successful
  claim comment records expiry `2027-01-17 14:24 UTC`.
- Open TauCeti PR search for `"ModelCategories" "3.2.7"`: **0**.
- Open TauCeti PR search for `"fibrant cospan"`: **0**.
- Open TauCeti PR search for `"IsHomotopyCartesian"`: **1**, #67129, whose five current files are
  all under `TauCeti/Topology/Homotopy/`; none is under ModelCategory.
- Broader open PR search for `"homotopy cartesian"`: **3**, #67129, #66811 and #59123.
  Their current file lists contain respectively 5, 13 and 5 files and **zero ModelCategory paths**.
  They concern topological π-finiteness, stable quasicategories and straightening simplices, not
  ModelCategories §3.2.7.
- Open TauCetiRoadmap Intention search for `"ModelCategories" "3.2.7"`: **1**, the programme's own
  #7256. No competing claim was found.

This is a launch-readiness audit, not a claim that no unindexed code exists and not CI or reviewer
approval. Refresh upstream main and open PRs at launch and again before any future submission.
