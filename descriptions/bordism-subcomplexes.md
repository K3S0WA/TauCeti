Title: feat: excision and Mayer–Vietoris in unoriented bordism for subcomplexes
WAITING on `claude/rel-bordism-mayer-vietoris` and `claude/bordism-pair-isomorphism`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves excision in unoriented bordism for a Hausdorff CW complex that is the union of two subcomplexes, and states the Mayer–Vietoris sequence so that it applies to them. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "pair/triple long exact sequences, excision and Mayer–Vietoris with their actual witness maps".

- `RelBordismGroup.excisionMap_bijective_of_subcomplexes`: the inclusion induces an isomorphism from the group of `(B, A ∩ B)` to that of `(X, A)`.
- `BordismGroup.mayerVietorisBoundary` and the theorems on exactness and naturality now assume that the excision homomorphism is bijective in every dimension, instead of that the interiors of `A` and `B` cover `X`. The old case is `excisionMap_bijective`, the new one the theorem above.

Not here: other excisive pairs, such as closed cofibrations.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing..
- Q3 Hypotheses: checked — the union is everything: for `X` two points and `A = B` one of them, the group of `(B, B)` is zero and that of `(X, A)` is not. The sets are subcomplexes: in `[0, 1]` take `A = [0, 1)` and `B = {1}`; the group of `(B, ∅)` is `ℤ/2` in dimension zero and that of `(X, A)` is zero.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
