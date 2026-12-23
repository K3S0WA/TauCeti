# Quality pass — `pr/bifibrant-derivability-r2` (MC §1.2.2)

- **Upstream base:** `0bb1a10d622b69f3cce44c69d651ef7e03a8878b` (newest upstream main at preparation).
- **Exact head:** `092c800f3e86dc75270573bdb4466cf9a208efaf`.
- **Only file:** `TauCeti/AlgebraicTopology/ModelCategory/DerivabilityStructureBifibrant.lean`,
  154 lines; SHA-256 `d289b01a76083037aed38bd44ae98b96e126a2124ae060a7306a52e1aed655bd`.
- **Content:** the selected opposite-transport proof from `16a6b133b39377bd2e63f9dc2c5f7837c784a710`,
  with only the two named class-valued public instances and private scaffolding. No Checks or
  Consumer module is packaged; the direct-constructor alternative is not stacked.
- **Receipt:** `092c800f3e86-20261223T093911-u08unbds`, archived in
  `mc-1.2.2-r2-verifier/receipt.json`; `ok=true`, `complete=true`, `dirty=false`. All six stages
  pass: cache-mathlib 10s, cache-tauceti 12s, build 163s, test 50s, lint 359s. Twenty-seven
  declarations, zero axiom violations; 82,479 module opt-ins. This is local verification, not external CI.

Quality pass:
- Q1 Mathlib duplicates: checked — **no Mathlib file at pin `3b556f815b813d7d43e156c4ffc2c07abb413ce0` already has these two instances.** Exact searches for `isRightDerivabilityStructure_ιCofibrantObjectLocalizerMorphism` and `isLeftDerivabilityStructure_ιFibrantObjectLocalizerMorphism` returned none. Inspection of `BifibrantObjectHomotopy.lean`, the derivability constructors and localized-equivalence transport APIs found the localizer morphisms and general machinery, but no right/left derivability instance for either bifibrant inclusion; see `r2-duplicate-pinned-mathlib.log`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main `0bb1a10d62` has neither the target path nor either declaration. Live GitHub open-PR searches for `bifibrant` and `DerivabilityStructureBifibrant` at 2026-12-23T09:50:30–31Z both returned `total_count=0`, `incomplete_results=false`; raw query records are in `r2-open-pr-search.json`. The direct-constructor local alternative is excluded from this package, and no other PR is a prerequisite.
- Q3 Hypotheses: declined — no counterexample was constructed for removing the category or `[ModelCategory C]` data, because those are the formation premises of the exact two target instances rather than optional logical strengthenings. The model structure supplies the cofibrancy, fibrancy, bifibrant-resolution, factorization and lifting facts used by the proof. No additional connectedness, arrow-resolution, localized-equivalence, accessibility or smallness assumption was introduced, and no minimality claim is made.
- Q4 Section variables: checked — every private helper and both public instances use the shared category/model-category data; opposite-category constructions are confined to the left result and do not leak unused variables into the right result. The exact-head full warning and scoped lint stages pass.
- Q5 Proofs of at most 50 lines: checked — all declaration spans were inspected; the longest is 29 lines for `isConnected_rightResolution`. Opposite-property equivalences, localizer transports, connectedness and arrow resolutions are separated into private helpers rather than repeated in the public instances. Actual `long_lines.py`, exact-source warning-fatal replay, the 1,920-job named precheck and the full verifier all pass.

Rules 1–21 checklist: both class conclusions are named instances with no `inst...` prefix; only the
category/model-category data are required. The public surface does not restate a constructor, field,
or an alternative characterization. Private general opposite-equivalence/localizer helpers are
stated once and reused; no anonymous example, duplicate public wrapper, Checks/Consumer file, new
axiom, `sorry`, `native_decide`, `set_option`, or meta code occurs. The branch is one independent
154-line file with no unmerged helper and satisfies all size and namespace/name checks.
