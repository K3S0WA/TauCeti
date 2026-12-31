Title: feat: cut relative cycles and relative bordisms
WAITING on `claude/rel-bordism-trans` and `claude/sublevel-embedding`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

Let `X` be the union of the interiors of `A` and `B`. This PR proves the two geometric facts behind excision for unoriented bordism. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Use smooth separating hypersurfaces and collars for geometric excision".

- `RelBordismCycle.exists_relBordant_map`: every relative cycle for `(X, A)` is relatively bordant to one for `(B, A ∩ B)`.
- `RelBordism.relBordant_of_mapsTo_interior`: two relative cycles for `(B, A ∩ B)` that go to the interior of `B`, and are relatively bordant for `(X, A)`, are relatively bordant for `(B, A ∩ B)`.

In both cases the manifold is cut along a regular level of a smooth function, given by Sard's theorem, that separates the part outside the interior of `B` from the part outside the interior of `A`.

Not here: the excision isomorphism, which is the next PR.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — the interiors cover: for `A = B = ∅` and `X` a point, a point is not bordant to a cycle over `∅`; for `X = ℝ`, `A = (-∞, 0]`, `B = (0, ∞)`, the point `1` bounds for `(X, A)` and not for `(B, ∅)`. In `relBordant_of_mapsTo_interior` the cycles go to the interior of `B`, since the manifold is cut away from them. Excision shows afterwards that the conclusion also holds without this condition; it is removed there, by replacing the cycles with bordant ones.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
