This PR proves the universal property of inserters by an explicit type-level equivalence between functors into an inserter and pairs of a functor and a natural transformation. Advance `ModelCategoryTheory/AccessibleLimits/README.md`, §2.1.6.

The canonical `lift` uses the given naturality equation for every morphism, extraction is through `Inserter.proj` and `Inserter.τ`, and `functorEquiv` proves both inverse laws, including arbitrary-map reconstruction. Public computation lemmas expose the object, map, projection, structure-transformation and round-trip equations. No accessibility or finality hypothesis is used.

The exact head `2762dcd8dadca3b0a42af6e5da2f30e6a90cb398`, based on `158368fae077f8a205ba5e719301c313f12b12de`, adds one 104-line module. Full local verifier receipt `2762dcd8dadc-20261221T172414-b3eifinp` is complete and clean: cache-mathlib, cache-tauceti, build, test and lint all pass, with 20 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not a claim about external CI.

Roadmap: ModelCategoryTheory

<!--tauceti-target:v1 {"focus":"ModelCategoryTheory","id":"accessible-limits-2.1.6"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — inspected the pinned `Inserter/Basic.lean`, `Limits.lean`, `Accessible.lean` and related functor/equivalence APIs. They provide `proj`, `τ` and morphism data but no functor/pair equivalence or this canonical `lift`; none of the 13 declarations is a renamed Mathlib result.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — current main `08f33bc6416fc0dd0d21d5d737bf199d45341239` contains only `Inserter/Limits.lean`, and fresh open-PR searches for `inserter`, `functorEquiv` and the universal property returned zero matches. The separate local cone-category alternative is not included in this package.
- Q3 Hypotheses: checked — there are no added truth premises. Every category instance, functor, natural transformation and morphism argument is needed to state its declaration; no accessibility, finality, smallness or model-structure hypothesis was introduced, so there is no substantive retained premise requiring a counterexample.
- Q4 Section variables: checked — each declaration uses the shared `X`, `K`, `L` category variables and its own functor/natural-transformation arguments; no hidden or unused section binder was introduced. The complete warning and scoped lint stages pass on the exact source.
- Q5 Proofs of at most 50 lines: checked — all 13 declaration spans were inspected. The longest is 13 lines for `functorEquiv`; the rest are at most 7 lines, with the two inverse arguments kept together in the main equivalence and short computation lemmas for reuse.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
