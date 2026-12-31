Title: feat: relative bordism is an equivalence relation
WAITING on `claude/rel-bordism-cylinder` and `claude/rel-bordism-end`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

Two relative bordisms with a common end can be glued along it (`RelBordism.nonempty_glue`), so relative bordism is an equivalence relation. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.4 Collared witnesses (B1.2)": "Prove reflexivity, symmetry and transitivity by these witnesses, including their relative versions.", with the API item "collar gluing composes witnesses". The equivalence relation is needed for "3.1 Bordism quotient (B2.1)".

- `RelBordant s t`, with `refl`, `symm`, `trans`, `equivalence`, `setoid`. It is compatible with disjoint unions and with maps of pairs.

The end `s` is a manifold with boundary, a part of codimension zero of the boundary on both sides. Delete from both manifolds all boundary points outside the interior of `s` and glue along the interior of `s` with `BoundaryPushout`. The result is an open manifold, and the glued bordism is a compact regular sublevel in it.

Not here: the group (next PR). For closed manifolds transitivity is `claude/bordism-trans`; the proof here does not use it.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — `nonempty_glue` has only the two bordisms as hypotheses. With the first one missing: `s` empty, `t` a point, `A` empty.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
