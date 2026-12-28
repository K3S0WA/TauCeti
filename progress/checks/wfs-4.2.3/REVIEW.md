# WFS §4.2.3 — coordinator acceptance

Accepted and integrated exact head: `fe09e95b0e6614f277850b7e4b8793f1facc74e0`.
Base: accepted §4.2.2 head `97470e1b997e8fe16b206699936724fff8ccc0af`.
Branch: `wfs/accessible-lifting`; `integrated/mc-cat-model` fast-forwarded to the same head.
Ultramath `smy7bzbd1` ended solved.

Scope is exactly two existing modules, **+94/−3**:

- `LeftLiftedWeakFactorization.lean`: `isAccessibleWFS_leftLifted`;
- `RightLiftedWeakFactorization.lean`: `isAccessibleWFS_rightLifted`.

The left proof uses `leftLiftedFactorizationChosen` and accessibility of
`P.rightAdjoint ⋙ P ⋙ Arrow.rightFunc`; the right proof uses `rightLiftedFactorizationChosen` and
accessibility of `P.leftAdjoint ⋙ P ⋙ Arrow.leftFunc`. Local presentability and the projection
adjunctions come from the accepted packages. The projection and its chosen adjoint are accessible,
and composition with the accessible endpoint functor finishes. These are the actual middle functors,
not an old `⊤` package or a conditional WFS-only result. Signatures match the roadmap exactly.

## Independent coordinator gate

- Warning-fatal two-module build: **3,150 jobs, pass**.
- Both exact-source warning-fatal replays: **pass**.
- Ordinary-import general and concrete `Type 0` consumers: **pass**.
- Both Q3 counterexample suites: **pass**.
- Two principal axiom reports, only `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **238 declarations, zero violations**.
- Focused two-module module-system check: **pass**.
- Exact-base scoped lint: **236 declarations, zero new findings**, diff **+94/−3**.
- Declaration spans at most **44**; new theorem spans **30** including documentation; lines at most
  **100** characters.

`QUALITY.md` covers both declarations and their hypotheses, including explicit counterexamples for
`h` and source local presentability, and specific `declined` reasons for the adjoint directions.
No full verifier, external CI, push, PR, issue or comment was performed.
