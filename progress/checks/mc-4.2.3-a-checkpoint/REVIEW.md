# MC §4.2.3 Smith-route checkpoint review — not the full theorem

Reviewed clean head `1c9217ea0dc79b46ca99d3ed4d7aefe9b9e3db12` on
`pr/pseudo-generating-model`: seven TauCeti files, +1254/-27, containing PG data/API, Simpson 8.7.8
natural presentation, filtered closure/subset presentations, coherent lifting refinements, a
filtered-presentation-to-solution-set theorem, and named Smith generator/model/combinatorial APIs.

These are substantial independent prerequisites. In particular, `FilteredLifting.lean` constructs
coherent lifting refinements and proves right-lifting/presentability for closed presentations, while
`solutionSetConditionAt_of_exists_filtered_colimitPresentation` directly converts the exact
Proposition 9.9.3 input into a solution set without an accessibility assumption.

It is not a proof of Simpson Theorem 9.9.7. Proposition 9.9.3 is supplied as the new theorem's
input, not proved. Corollary 8.7.7 remains unavailable; the separate P1a run has not completed it.
Additionally, `hSq : ∀ j, HasCardinalLT (LiftingSquare I (p.diag.obj j)) κ₂` is explicit rather
than derived from Simpson's `2^μ < κ` arithmetic. The Smith model and combinatorial certificate are
therefore conditional and cannot be submitted as the unrestricted target.

The member reports a 2,782-job warning-fatal build, all seven source replays, ordinary-import
consumer and standard-only axioms, native LocalAxioms **323/0**, exact-base lint **320 declarations/
13 linters/no findings**, focused isModule and spans at most 50. The coordinator inspected the exact
statements and receipt but did not rerun the full receipt for this rejected-as-incomplete checkpoint.
The head was preserved and the member was asked to continue only toward the actual presentation or
the explicit smallness arithmetic, not more packaging. No full verifier, external CI, push or PR is
claimed.
