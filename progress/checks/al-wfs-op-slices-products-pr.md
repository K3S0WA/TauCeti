This PR constructs the weak factorization systems induced on opposite, over, under and binary product categories, and proves that a functorial factorization realizes at most one weak factorization system. Advance `ModelCategoryTheory/WeakFactorizationSystems/README.md`, §1.1.3.

The opposite construction reverses the two classes. Over and Under use the classes created by their forgetful functors with explicit transported factorizations; the product uses two independent WFS inputs and componentwise classes. `leftMaps` and `rightMaps` are the exact `ofHoms` ranges of the functorial factorization's `i` and `p` maps. Both WFS classes equal their retract closures, and any second WFS containing the same factorization maps has the same classes. The class-valued constructions are instances, with no model-category, smallness, accessibility or local-presentability hypothesis.

The exact head `fbd52a5b1a60bf84d6571cbe6da85fa931d99298`, based on `08f33bc6416fc0dd0d21d5d737bf199d45341239`, changes one 300-line module. Full local verifier receipt `fbd52a5b1a60-20261221T181420-u09hr1lg` is complete and clean: all six stages pass, with 46 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"weak-factorization-systems-1.1.3"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected the pinned WFS, factorization, comma, lifting and retract APIs. Existing `IsWeakFactorizationSystem.mk'`, `MapFactorizationData.op`, `HasLiftingProperty.over`, `ofHoms` and retract arguments are reused rather than renamed; the slice/product factorization constructors, induced WFS instances and exact range/retract equalities are not supplied there.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — base `08f33bc6416fc0dd0d21d5d737bf199d45341239` has only the generic `isWeakFactorizationSystem_llp_rlp`. Live #63040 changes only Quillen adjunctions and #59149 is spectra-specific; neither supplies these generic constructions. The direct element-wise local alternative is not included in this package.
- Q3 Hypotheses: checked — category, morphism-property and factorization arguments are needed to state the declarations. WFS/HasFactorization assumptions are the exact mathematical inputs: with `L = R = ∅` in a category containing a nonidentity morphism, no factorization or induced WFS follows, so they cannot be discarded. The `hi`/`hp` realization conditions identify the second WFS; no stronger model-category or accessibility premise was added.
- Q4 Section variables: checked — every declaration uses its category, property, factorization or WFS binders; the second category appears only in product declarations, and there are no hidden section premises. Complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all 28 declaration spans were inspected. The longest is 21 lines for `wfs_unique`; shared factorization, lifting, retract-stability and range arguments are named once rather than repeated across the four constructions.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
