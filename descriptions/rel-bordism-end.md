Title: feat: prepare an end of a relative bordism for gluing
WAITING on `claude/rel-bordism-basic`, `claude/collar-extend` and `claude/codim-zero-embedding`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR prepares the gluing of two relative bordisms along a common end `s`, a manifold with boundary, for `TauCetiRoadmap/TangentialBordism/README.md`, "2.4 Collared witnesses (B1.2)": "Construct cylinders, reversed witnesses, disjoint union and gluing", and "2.5 Relative cycles (B1.3)": "Construct relative cycles and bordisms on pairs". The glued manifold would have a corner along `∂s`. It is avoided: only the interior of `s` is used for the gluing, and the result is cut out of an open manifold by a function. The PR constructs this function on one side.

- `RelBordism.GluingEnd`: a smooth function `f` on the bordism `W` with regular value zero in the interior, such that `{f ≤ 0}` meets `∂W` only in the interior of `s`, which on a collar has a fixed profile in the depth and in a function `α` on `s`, and a map to `X` such that the part of `{f = 0}` over `s` goes to `A`.
- `RelBordism.nonempty_gluingEnd`: it exists.

Not here: that every relative cycle has a function and a homotopy as in the hypotheses of `nonempty_gluingEnd` (`claude/rel-bordism-cylinder`, as `RelBordismCycle.exists_depth_push`), and the gluing itself, which needs both PRs.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: declined — in `nonempty_gluingEnd`, that `R 1` sends `{α ≤ 1}` to the boundary: `A` empty, `s` a point and `α = 0`, where a point of the level over `s` would have to go to `A`. `α` zero near the boundary: `α = 2` on a cycle with boundary, where `{f ≤ 0}` meets `∂W` in all of `s`. `R` starts at the identity and fixes the boundary: `R` is extended by the identity to `W`, and is needed for the map to agree with the given one on the other end. `α ≥ 0`: declined; it is used to keep the zeros of the profile away from its cut-off; I have no counterexample.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
