Title: feat: the inclusion of a regular sublevel is a smooth embedding

Roadmap: TangentialBordism

The sublevel `{f ≤ a}` of a smooth function at a regular value is a manifold with boundary. This PR proves that its inclusion in the ambient manifold is a smooth embedding, also at the boundary points (`isSmoothEmbedding_subtypeVal_scalarRegularSublevel`). It is a prerequisite of excision, `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Use smooth separating hypersurfaces and collars for geometric excision". There a manifold is cut along a regular level, and the piece has to be embedded in it with codimension zero.

Not here: the same statement for a corner, that is for the intersection of two sublevels.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no regular sublevels.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the file on main had that the inclusion is smooth with invertible derivative. That gives an immersion at interior points only, since `IsImmersionAt` asks for a normal form in charts. Searched the open PRs for regular sublevel embedding: nothing.
- Q3 Hypotheses: checked — regular value: the statement is about the smooth structure which this hypothesis defines. `finrank ℝ E = n + 1` is the dimension of the model of that structure. `1 ≤ m`: the structure is defined for functions that are at least once continuously differentiable.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
