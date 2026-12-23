# AL §4.1.1 Direction B — coordinator acceptance

Accepted `fd818d46043cbd945cec19daccdd0d26b8b1586d` on
`al/functor-category-accessible`, based on `bfde00d2363d4ca03539843d9a6e4eb22b08c867`.
The sole changed source has SHA-256
`9e02e388d66aab6163aa3968f165d0659a624bc3fe0acb04f8857c87e6e03e0b`.

The independent construction uses a prefunctor inserter over the total-arrow sigma index
`Σ X Y : C, X ⟶ Y`, then one ordinary equifier of `NatTrans.pi'`-packed identity and composition
laws. It does not use A's joint-equifier API. The sigma index makes reconstruction definitional
without dependent `Arrow.mk` transport. `toModel`, `ofModel` and `functorModelEquivalence` give
the actual strict evaluation-compatible equivalence.

The cardinal bounds are proved from `HasCardinalLT (Arrow C) κ`. Accessibility and the chain of
model/prefunctor/product presentability characterizations give both pointwise directions. No
stronger chain-free Arrow result is stated. Evaluation accessibility, discrete-diagram
presentability and Type/PUnit non-vacuity are included.

Independent coordinator replay passed actual `long_lines.py`, the **2,816-job --wfail** build,
the exact-source warning-fatal replay, **6** principal signature/axiom reports (only `propext`,
`Classical.choice`, `Quot.sound`), native LocalAxioms (**91 declarations/zero violations**), the
focused one-module `isModule` audit, exact-base scoped lint (**91 declarations/13 environment
linters/no findings**), and declaration spans at most **48**. The exact one-file TauCeti-only diff
is clean and the final hash is unchanged.

This is a complete local alternative, not full verification or external CI. A remains selected
and integrated; B is preserved at its exact accepted head and is not stacked. The run ended
solved with both accepted.
