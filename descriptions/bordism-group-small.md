Title: feat: the bordism groups are small and independent of the universe
WAITING on `claude/bordism-group` and on #76294 (smallness of diffeomorphism classes). Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR shows that the size of the unoriented bordism groups is no obstacle. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.6 Small representatives (B1.4)", which notes that "quotienting all Type-u manifolds does not itself produce a Type-u group", and asks that "changing universe transports quotient classes through mutually inverse maps".

- `BordismGroup.small`: for `X : Type v`, the group `BordismGroup.{u} n X` is small in `Type v`, for every `u`.
- `BordismGroup.universeEquiv`: the groups made from the manifolds in `Type u` and in `Type u'` are isomorphic. A class goes to the class of any cycle in the other universe that is diffeomorphic to it over `X` (`universeEquiv_mk`). The isomorphisms are inverse to each other, compose, and are natural in `X`.
- `Bordant.of_diffeomorph`: being bordant is unchanged when the two cycles are replaced by cycles, possibly in another universe, that are diffeomorphic to them over `X`. It is in a file of its own, `Bordism/Diffeomorph.lean`, with the existence of such cycles (`BordismCycle.exists_diffeomorph_comp_eq`).

Not here: representatives embedded in a Euclidean space, and codes for them.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no bordism relation (looked for `Bordism` and `Bordant`) and so no statement on its classes; `small_of_surjective` and `Shrink.homeomorph` are reused.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has no bordism groups (looked for `BordismGroup` and `Bordant`). `ModelWithCorners.small_quotient_of_diffeomorph` and `SingularManifold.exists_diffeomorph_comp_eq` of #76294, `Homeomorph.pullbackDiffeomorph`, `ModelWithCorners.small_of_lindelof` and `Diffeomorph.restrictBoundary` are reused. Searched the open PRs for bordism, BordismGroup and SingularManifold: #76294 is the only one on universes.
- Q3 Hypotheses: checked — kept with a counterexample in dimension 0. The bordism assumed in `Bordant.of_diffeomorph`: a point and the empty manifold. The two compatibilities there and the one in `universeEquiv_mk`: a point mapped to two different points of a discrete space.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
