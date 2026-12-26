# Quality pass — `pr/sub-inserter-accessible-r1`

Quality pass:
- Q1 Mathlib duplicates: **checked** — the repair replaces duplicate arguments by
  `IsCardinalFiltered.coeq`, `IsCardinalAccessibleCategory.uniformization_pair` and
  `Cardinal.SharplyLT.exists_of_pair`. Exact-name and nearby-statement searches of the pinned
  source found only the intentionally generalized canonical-diagram construction and the credited
  comma-category analogue. No alternate implementation of the new accessibility results was
  introduced.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — the exact-base source search
  found only an unrelated SAGBI `exists_common_stage_family`. The open-PR comparison identified
  #69362, #70400, #67569 and this #71118; their stated APIs do not duplicate these inserter
  accessibility/smallness declarations. The moved modules update all branch-local imports and
  retain no forwarding aliases.
- Q3 Hypotheses: **checked** — the review distinguishes proved drops/counterexamples from
  explicitly declined minimality claims.
  - The counterexample for accessibility of `K` is the discrete category on all types in a
    universe: all other formation hypotheses can hold, but the inserter is equivalent to `K` and
    cannot have an essentially small generator.
  - Non-locally-small `K` or `L` gives the corresponding smallness/accessibility failures;
    `Nonempty ι` in `exists_coequalize_underlying` is **declined**, not supported by the unrelated
    discrete example. It chooses the common morphism used in the statement.
  - `[LocallySmall L]` specifically in `isDenseAt_ι_inverseImage_proj` is **declined** because
    the proof uses essential smallness of the inverse-image canonical diagram; no counterexample
    to the density statement is claimed.
  - `[IsAccessibleCategory L]` in the final theorem is **declined** because two-functor
    uniformization is used; local smallness alone is not asserted to suffice.
  - Remaining proof-used regularity, accessibility, presentability, chain-colimit, well-order and
    small-index hypotheses are explicitly **declined** where no counterexample was verified;
    none is described as discharged or minimized.
- Q4 Section variables: **checked** — all four warning-fatal source replays and exact-base
  unused-argument lint pass. Ordinary-import consumers check the public signatures and infer both
  new accessibility instances without hidden binders.
- Q5 Proofs of at most 50 lines: **checked** — the independent declaration-to-next-declaration
  audit checks all four files. Its maximum is **49** for `exists_common_pentagon`; the other
  maxima are 27, 11 and 29.

No unaddressed review finding is known. No full verifier, external CI or public GitHub action is
claimed by this local quality pass.
