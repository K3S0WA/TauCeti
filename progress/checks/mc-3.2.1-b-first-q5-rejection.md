# First Q5 rejection — ModelCategories §3.2.1 Direction B

2026-12-21T22:27:15Z. Candidate `584c3fb76c9805a55cf09ac781245d295a4fea97` on base
`c3f54c2e8b4c61f172fb7429e824067a355e3128`.

The five-module mathematical package was independently copied and compiled, and the selected named
build passed **2222 jobs**. The official native checker on fresh coordinator artifacts passed
**189 declarations with zero violations**. Twelve principal axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. There is no mathematical counterexample or build failure
in these results.

Delivery is nevertheless rejected pending Q5 repair. Exact declaration spans in
`TauCeti/AlgebraicTopology/ModelCategory/Projective/Span.lean` are:

- `hasLiftingProperty_of_spanRelative`: lines 85–138, **54 lines**;
- `spanFactorization`: lines 139–205, **67 lines**.

The repository requires declaration/proof spans of at most 50 lines or a concrete reason why a
proof cannot be split. These have natural left/right stages, so m2 was asked to extract documented
helper lemmas (or justify an unsplittable proof), recommit, and rerun the copied five-module replay,
the named build, native checks and a span-by-span line-count audit. The theorem statements,
latching orientations and model structures must remain unchanged.
