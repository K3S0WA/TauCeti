This PR defines left and right proper model categories, proves that right properness of `C` is equivalent to left properness of `Cᵒᵖ`, and establishes both forms of properness for Over and Under categories. Advance `ModelCategoryTheory/ModelCategories/README.md`, §3.3.1.

The class fields use the exact pushout/pullback and leg orientation of the roadmap. Two reusable transport lemmas transfer properness along functors that preserve the relevant squares and cofibrations/fibrations and preserve and reflect weak equivalences. The four comma-category instances apply these lemmas to the actual forgetful square maps. Both directions of the opposite equivalence use the corresponding `sq.unop` or `sq.op` square and the pinned opposite model structures. No extra cofibrancy, fibrancy, accessibility, smallness or finite-(co)limit hypothesis is introduced.

The exact head `6d5a6071a2182f24a61fed4d0e66108f7fa5608f`, based on `24869322a9108e15c50b3b1279c6d286145f1907`, adds one 134-line module. Full local verifier receipt `6d5a6071a218-20261221T235305-xeg7rkqq` is complete and clean: all six stages pass, with 21 compiled declarations and zero axiom violations in the selected module. An ordinary public-import consumer checks both field eliminations, both opposite directions and all four instances. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"model-categories-3.3.1"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected `ModelCategory/Over.lean`, `ModelCategory/Opposite.lean`, the comma square APIs and present properness declarations. Mathlib supplies the model structures and underlying class transports used here, but no `IsLeftProper`, `IsRightProper`, their opposite equivalence or the four concrete properness instances.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the reviewed upstream base has no properness declaration with these names or defining formulas. Exact preflight searches for `IsLeftProper`, `IsRightProper` and `ModelCategory.over` returned no open PR, and only own Intention #7256 matched. The smaller direct alternative remains a separate local proof and is not stacked with this package.
- Q3 Hypotheses: declined — the final class fields match `Suggested.lean` exactly and the opposite/four concrete instances have only the intended base properness hypothesis. Every binder was inspected, but explicit countermodels dropping the square-preservation, class-preservation and weak-equivalence-iff arguments of the two general `of_map` helper theorems were not constructed; this is not claimed as a complete counterexample audit for those helpers.
- Q4 Section variables: checked — inspected full signatures for every declaration. Only the two universe pairs required by the general functor lemmas are present, and the final opposite/Over/Under results capture no additional category, properness or limit variable. Warning-fatal replay and complete scoped lint pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — independently audited all nine explicit declarations. The longest is the 18-line opposite equivalence; the two reusable transport lemmas and four six-line instance applications avoid duplicating the square-transfer proof.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
