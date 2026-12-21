This PR proves that the inclusion of bifibrant objects into cofibrant objects is a right derivability structure and the inclusion into fibrant objects is a left derivability structure. Advance `ModelCategoryTheory/ModelCategories/README.md`, §1.2.2.

The right instance uses `IsRightDerivabilityStructure.mk'`, with connectedness obtained from bifibrant resolutions and a terminal-fibration lift and arrow resolutions from `bifibrantResolutionMap`. The left instance uses `isLeftDerivabilityStructure_iff_op` and `isRightDerivabilityStructure_of_equivalences` through explicit bifibrant and cofibrant/fibrant opposite-category equivalences, returning to the exact fibrant inclusion with `Iso.refl _`. Only the category and model-category instances are required; the resolution and transport scaffolding is private.

The exact head `16a6b133b39377bd2e63f9dc2c5f7837c784a710`, based on `08f33bc6416fc0dd0d21d5d737bf199d45341239`, adds one 154-line module. Full local verifier receipt `16a6b133b393-20261221T194358-armhhc7r` is complete and clean: all six stages pass, with 27 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"model-categories-1.2.2"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected the pinned `BifibrantObjectHomotopy.lean`, derivability constructors and localized-equivalence transport APIs. The localizer morphisms and localized-equivalence instances are reused; no existing right/left derivability instance for either inclusion is duplicated.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main has no target instance. Open PR #64598 is K-flat/derived-tensor work and does not supply these bifibrant inclusions; no open `bifibrant` PR was found. The direct-constructor local alternative is excluded from this package.
- Q3 Hypotheses: checked — only the category and `[ModelCategory C]` premises appear. The model structure supplies exactly the cofibrancy, fibrancy, resolution, factorization and lifting facts used by the statements; no additional connectedness, arrow-resolution, localized-equivalence, accessibility or smallness hypothesis was introduced. Category/universe data are needed to state the inclusions.
- Q4 Section variables: checked — every private helper and both public instances use the shared category/model-category data; the opposite-category constructions are confined to the left result and do not leak unused variables into the right result. Complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all 12 declaration spans were inspected. The longest is 29 lines for `isConnected_rightResolution`; opposite-property equivalences, localizer transports, connectedness and arrow resolutions are separated into private helpers rather than repeated in the public instances.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
