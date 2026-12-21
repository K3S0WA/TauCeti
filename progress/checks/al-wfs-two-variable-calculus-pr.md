This PR proves the two-variable pushout-product closure theorem for lifting properties: if every `I₁`/`I₂` pushout-product corner lies in `K.rlp.llp`, then every `I₁.rlp.llp`/`I₂.rlp.llp` corner lies there too. Advance `ModelCategoryTheory/WeakFactorizationSystems/README.md`, §1.2.1.

The implementation defines the actual `ofHoms` class of `F.PushoutObjObj.ι` maps and proves a universal lifting equivalence between pushout and pullback corners from the pinned parametrized-adjunction API. Both independent closure steps use antitone `rlp` and `rlp_llp_rlp`; the final theorem concludes literal `K.rlp.llp sq.ι` for arbitrary closure maps and an explicit corner. Only restricted `Nonempty` corner hypotheses are required: `F.ExistsPushoutObjObj I₁ I₂.rlp.llp`, `G.ExistsPullbackObjObj I₁ K.rlp`, and `H.ExistsPullbackObjObj I₂.rlp.llp K.rlp`. There are no global-limit, monoidal, model-category or accessibility assumptions.

The exact head `aeaa61d3e5420825f8e02defb1a3fcdb5b608a21`, based on `08f33bc6416fc0dd0d21d5d737bf199d45341239`, adds the 241-line main module and 44-line consumer. Full local verifier receipt `aeaa61d3e542-20261221T191138-q2tytycf` is complete and clean: all six stages pass, with 35 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"weak-factorization-systems-1.2.1"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected the pinned `ParametrizedAdjunction`, `PushoutObjObj`, `PullbackObjObj` and lifting-property APIs. Their corner structures and binary lifting equivalence are reused; no existing `ofHoms` pushout-product class or two-variable `rlp.llp` closure theorem is restated under a new name.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main has no generic §1.2.1 result. #59157 and #59140 are specialized simplicial-set constructions; #59146's directional pullback-corner helpers do not define this pushout-product class or prove the complete two-variable closure theorem. No open-PR source is imported or copied, and the shorter direct local alternative is excluded from this package.
- Q3 Hypotheses: checked — each retained premise has a distinct role. `hF` chooses the generator pushouts and `hG`/`hH` choose the pullbacks needed to state and apply universal corner transposition; where the corresponding corner does not exist, that transposition statement cannot be formed, so these witnesses do not follow from adjunction alone. The `I₁`/`I₂` generator and closure memberships are the exact theorem inputs, with no stronger global-limit, model-category or accessibility assumption.
- Q4 Section variables: checked — all category, bifunctor, adjunction, property and corner binders are used by the relevant declaration; `G` and `H` remain separate and are not hidden in section-wide instances. Complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all 11 main declaration spans were inspected. The longest is 25 lines for `pushoutProduct_le_llp_rlp_right`; corner indexing, universal transposition and the two closure steps are separated into reusable declarations rather than duplicated square proofs.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
