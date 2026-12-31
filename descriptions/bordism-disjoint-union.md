Title: feat: unoriented bordism of disjoint unions
WAITING on `claude/bordism-compact-support` and `claude/bordism-pair-isomorphism` and `claude/rel-bordism-excision` and `claude/rel-bordism-triple`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves that the unoriented bordism groups of the disjoint union of any family of spaces, or of pairs, are the direct sums of the groups of the members. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Prove arbitrary disjoint unions and filtered CW continuity from compact source support."

- `RelBordismGroup.sigmaEquiv`, `BordismGroup.sigmaEquiv`: any family; on a summand the isomorphism is induced by the inclusion (`sigmaEquiv_of`).
- `RelBordismGroup.sumEquiv`, `BordismGroup.sumEquiv`: two members, in two universes, with the product instead of the direct sum.
- `RelBordismGroup.map_bijective_of_isOpenEmbedding`: excision for an open embedding.

Not here: the wedge axiom for pointed spaces; the statement that bordism is a homology theory.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing.
- Q3 Hypotheses: checked — `map_bijective_of_isOpenEmbedding`: the interior of `B` has to contain the complement of the image: for `X = ∅` and `B = ∅` the map goes to the group of `Y`, which is not zero for `Y` a point. `sigmaEquiv` has no hypotheses; the direct sum cannot be the product, since a compact manifold meets finitely many members.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
