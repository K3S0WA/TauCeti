Title: feat: maps of pairs that induce isomorphisms of bordism groups
WAITING on `claude/rel-bordism-exact`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves by the five lemma that a map of pairs `(X, A) → (Y, B)` induces isomorphisms of unoriented bordism groups if `X → Y` and `A → B` do. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "pair/triple long exact sequences". It is used for excision in CW complexes and for disjoint unions in the same section.

- `RelBordismGroup.map_bijective`: the five lemma for the sequences of two pairs. In dimension zero the sequences end, and four terms are enough.
- `RelBordismGroup.map_bijective_of_homotopyEquiv`: the case that `X → Y` and `A → B` are homotopy equivalences. Their inverses need not be compatible.
- `RelBordismGroup.homeomorphEquiv`, `homeomorphEquiv_apply`: the isomorphism of a homeomorphism of pairs.
- `RelBordismGroup.ofAbsolute_bijective`, `BordismGroup.map_bijective`: `emptyEquiv` and `BordismGroup.congr` as statements about the maps.

Not here: maps that are isomorphisms only below some dimension.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups. The five lemma is Mathlib's.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing.
- Q3 Hypotheses: checked — `A → B` has to be an isomorphism too: the identity of `[0, 1]`, as a map of pairs from `([0, 1], ∅)` to `([0, 1], [0, 1])`, goes from `ℤ/2` to `0` in dimension zero.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
