This PR defines homotopy colimit cocones and homotopy limit cones in arbitrary localizations and proves that both universal properties are independent of the chosen localizations. Advance `ModelCategoryTheory/ModelCategories/README.md`, §3.1.1.

`homotopyConst` is the actual `Localization.lift` of the constant-diagram functor, with its factorization isomorphism. The cocone and cone Hom maps use the exact image data and are bijective precisely under the stated universal properties. Canonical localization equivalences transport those maps and their bijections through explicit component formulas and transport squares. The development also supplies `desc` and `lift` maps with specifications, without requiring a model structure, accessibility, global-(co)limit existence, or assumptions beyond `SmallCategory J` and the localization data.

The exact head `fdccdaf03129cf462c0f59cd81d43951c346072c`, based on `c3f54c2e8b4c61f172fb7429e824067a355e3128`, adds the 317-line main module and 65-line named consumer. Full local verifier receipt `fdccdaf03129-20261221T211447-fr_bafx1` is complete and clean: all six stages pass, with 47 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"model-categories-3.1.1"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected localization lifting, `compUniqFunctor`, `liftNatIso`, `homCongr` and cone APIs. Their factorization and equivalence machinery is reused; no existing predicate packages the exact localized cocone/cone Hom bijections and both invariance theorems.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main has no generic model-category homotopy-colimit definition or localization-invariance theorem. #64773, #64741 and #64711 are quasicategory/simplicial-set constructions, not this statement. The derived/orthogonality local alternative is excluded from this package.
- Q3 Hypotheses: checked — the only inputs are the category/weak-equivalence data, `SmallCategory J`, the diagrams and the chosen localizations, all needed to state the exact Hom maps and bijections. No model structure, accessibility, global-colimit, smallness or additional truth premise was introduced.
- Q4 Section variables: checked — every category, diagram, localization and compatibility binder is used by the corresponding definition or transport proof; `DJ` is not silently identified with `J ⥤ D`. Complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all 26 main declaration spans were inspected. The longest is 30 lines for `homotopyLimitMap_transport`; constant-functor construction, component formulas, Hom transport and the two invariance proofs are separated rather than duplicated.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
