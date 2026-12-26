# AL §3.2.2 — integrated coordinator acceptance

Base: integrated AL §3.2.1 head `8dafcc8b55e1dce6f82840bb8ed213d55039bb2d`.
Final integrated head: `5c005618f7316a2c7386a3b654613db259a6def4`.

Accepted direction heads, preserved on their own branches:

- `al/strict-pseudopullback-fully-faithful`: `5c1471291ede937f12fde9c17c3cd335a636ca35`,
  replayed as `db7dc65e69c0edd134c6ee243c22a29c0b60a2ca`;
- `al/strict-pseudopullback-ess-surj`: `b95b3b3385390bc1fbdad0b05269b2a3fbd0d2ef`.

The integrated source has exactly one `toCategoricalPullback`, using `eqToIso X.eq`, with five
component equations and both projection functor equalities. Fullness and faithfulness hold for
arbitrary `P`. Essential surjectivity lifts the pseudopullback structure isomorphism through `P`,
constructs the strict object from the resulting equality, and applies `mkIso`/`IsHomLift.fac'`.
`categoricalPullbackEquivalence` uses `asEquivalence`, with its forward-functor equation.

Direction gates:

- Fully faithful: **2,168-job build**, source replay and comparison consumer, eight standard-only
  principal reports, native **97/0**, exact-base lint **97 declarations/no findings**.
- Essential surjectivity/equivalence: **2,168-job build**, source replay and consumer, eight
  standard-only principal reports, native **103/0**, exact-base lint **103 declarations/no
  findings**.

Integrated exact-head gate:

- One canonical file, **+106/−1** against the base; one comparison and one equivalence API.
- Changed-module `--wfail` build: **2,168 jobs, pass**.
- Exact-source warning-fatal replay: pass.
- m1's comparison consumer and an explicitly instantiated m2 consumer: pass. The latter supplies
  m1's explicit component arguments and applies the typed map lemma directly.
- Sixteen principal axiom reports: subsets of `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **101 declarations, zero violations**.
- Exact-base scoped lint: **101 declarations, 13 environment linters, no findings**.
- Actual long lines and declaration spans at most **34**: pass.

The first reconciliation exposed a cosmetic binder mismatch. Reverting to m1's already verified
explicit component binders and adapting the m2 consumer was the correct repair; a cosmetic implicit
formulation failed elaboration and was not retained. MISTAKES.md entry 349 records this process
lesson. No mathematical statement was weakened and no alias was introduced.

TauCeti#71735 was checked: it adds `mkIso` and base change, not this strict/pseudo comparison or
equivalence. No full verifier, full-library build, external CI, push, PR, issue or comment is
claimed. This is a local result on unmerged supplier PRs, not a stacked submission.
