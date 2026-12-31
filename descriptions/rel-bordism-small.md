Title: feat: the bordism groups of a pair are small
WAITING on `claude/rel-bordism-group` and `claude/bordism-group-small`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

The unoriented bordism groups of a pair `(X, A)` are made from all compact manifolds in a universe `u`. This PR proves that they are small in the universe of `X`, and that they do not depend on `u`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.6 Small representatives (B1.4)": "Changing universe transports quotient classes through mutually inverse maps."

- `RelBordismGroup.small`: the group of `(X, A)` for `X : Type v` is `Small.{v}`.
- `RelBordismGroup.universeEquiv`, with `_mk`, `_self`, `_symm`, `_universeEquiv`: the isomorphism between the groups made in two universes.
- `RelBordismGroup.map_universeEquiv`: it is natural in the pair.
- `RelBordismCycle.exists_diffeomorph_comp_eq`, `RelBordant.of_diffeomorph`: copies of cycles and bordisms in another universe.

Not here: embedded representatives in Euclidean space.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing. The proof has the form of that for closed manifolds in `Group/Small.lean`, and uses its general lemmas. The structures of cycles and bordisms are different, so the transport is written again.
- Q3 Hypotheses: checked — none.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
