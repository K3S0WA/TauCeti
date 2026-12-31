Title: feat: compose bordisms and define the bordism relation

Roadmap: TangentialBordism

This PR composes unoriented bordisms over a space and shows that being bordant is an equivalence relation. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.4 Collared witnesses (B1.2)", which asks for gluing of witnesses and to "prove reflexivity, symmetry and transitivity by these witnesses". It continues #68838, which has cylinders, reversal and disjoint unions.

- `Bordism.trans`: for a bordism `B` from `r` to `s`, a bordism `B'` from `s` to `t`, and smooth collars of the boundaries of both manifolds, the bordism from `r` to `t` glued along `s`. The gluing is `ComponentPushout` of #19872; this PR only identifies `s` with a union of boundary components on both sides.
- `Bordism.transInl`, `Bordism.transInr`: the inclusions of the two bordisms. They are smooth closed topological embeddings with invertible differentials, they cover the composite, and they meet exactly along `s`. The map to `X` and the boundary identification of the composite are described through them.
- `Bordism.transDesc`, `Bordism.trans_hom_ext`: continuous maps out of the composite are pairs of continuous maps that agree along `s`.
- `Bordant`, `Bordant.equivalence`, `Bordant.setoid`: the relation, which is compatible with disjoint unions (`Bordant.sum`) and with continuous maps `X → Y` (`Bordant.map`).

Not here: independence of the composite from the collars, orientations and other structures, relative bordisms, and the bordism groups.

Quality pass:
- Q1 Mathlib duplicates: checked — looked for `Bordism`, `Bordant`, `Cobordant`: Mathlib has only `SingularManifold`. The open proposal leanprover-community/mathlib4#31350 states the composition and the relation and leaves the collar theorem and the gluing open; it is credited in the file, no code is taken from it.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main was searched for `Bordant`, `Cobordant`, `BordismGroup`, `ComponentPushout` and files on cobordism; there is no other user of `ComponentPushout`, and `IsHomologyCobordism` has no composition. `diffeomorphOfInjectiveOfRangeEq`, `isLocalDiffeomorph_sumInl` and `SmoothCollar.retain` are reused. Searched the open PRs for bordism, Bordant, cobordism, cobordant, SingularManifold, ComponentPushout and gluing along the boundary: only #76294 and #76299 concern bordisms, and neither composes them. The library formal-math-library/quantum-topology has the bordism group of a space for oriented manifolds, with the relation shown to be an equivalence relation (`library/Canon/Bordism/SingularBordismGroup.lean`), and gluing of unoriented bordisms as composition in a bordism category; its unoriented group of a space is a quotient of the free abelian group on manifolds, so transitivity is not stated for it. The statements here are for `SingularManifold` of Mathlib and `Bordism` of #68838, and no code is taken from there.
- Q3 Hypotheses: checked — the collars are data of the construction; `Bordant.trans` needs none, since they exist by `nonempty_smoothCollar`. Kept with a counterexample: the bordisms assumed in `Bordant.symm`, `trans`, `sum` and `map`, since a point is not bordant to the empty manifold; the agreement along `s` in `transDesc`, for two cylinders on a point with different constant maps; each of the two equalities in `trans_hom_ext`, for maps that differ on the interior of one of two such cylinders.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 15 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
