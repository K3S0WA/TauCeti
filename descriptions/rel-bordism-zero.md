Title: feat: unoriented bordism of pairs in dimension zero
WAITING on `claude/rel-bordism-exact` and `claude/bordism-zero`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR computes the zeroth unoriented bordism group of a pair `(X, A)`: it is the free `ℤ/2`-module on the path components of `X` that do not meet `A`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)", check: "A finite collection of points in an infinite discrete space has finitely supported coordinates, not an arbitrary infinite product element."

- `RelBordismGroup.zeroEquiv`, with `zeroEquiv_ofAbsolute`: the isomorphism, and its value on a class of `X`.
- `RelBordismGroup.subsingleton_zero_iff`: the group is trivial exactly when `A` meets every path component.

Not here: higher dimensions.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing.
- Q3 Hypotheses: checked — none on `X` or `A`.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
