This PR proves homotopy extension and its dual in an arbitrary localization at weak equivalences. Advance `ModelCategoryTheory/ModelCategories/README.md`, §2.3.1.

For a cofibration between cofibrant objects and a fibrant target, the proof chooses a right-homotopy-class representative, converts the restriction equation to a right homotopy, and uses a good path object to return an ordinary map with exact restriction and the prescribed localization map. The dual independently chooses a left-homotopy-class representative and uses a good cylinder and covering homotopy to return an exact lift. Both strict helper lemmas are exposed, with no additional premise beyond the model category.

The exact head `6ce10111f39209fed040a9d43501b5df6ad69d0f`, based on `02914fb202af6e52004f565026b67287c163bdb3`, adds the 115-line main module and 43-line public consumer. Full local verifier receipt `6ce10111f392-20261221T201645-ml_6_zap` is complete and clean: all six stages pass, with 8 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"model-categories-2.3.1"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected `FundamentalLemma.lean`, the left/right homotopy-class bijections, cylinders and path objects. Their representative and lifting APIs are reused; no existing localization-level theorem returning both the exact ordinary equation and `L.map g = h` is renamed or wrapped unnecessarily.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main has no generic extension theorem. Open PR #59134 is simplicial-action/homotopy-orbit work and does not supply this result; no `leftHomotopyClassToHom` PR was found. The opposite-category local alternative is excluded from this package.
- Q3 Hypotheses: checked — the model structure supplies the factorization and lifting facts. `Cofibration i` is required for the extension lift, the cofibrancy of `A`/`B` for representatives and cylinder arguments, and fibrancy of `X` for the good-path-object homotopy relation; the dual uses the exactly reversed fibrancy/cofibrancy conditions. No accessibility, smallness or extra model-structure assumption was added.
- Q4 Section variables: checked — all category, localization, object and map binders are used by the corresponding helper or final theorem; the two localizations and left/right homotopy relations are not conflated. Complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all four main declaration spans were inspected. The longest is 21 lines for `exists_extension_of_map_comp_eq`; strict extension/lifting is isolated in two reusable helper lemmas and the two localization-level proofs remain independent.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
