Title: feat: regular sublevels as relative bordisms
WAITING on `claude/rel-bordism-basic` (relative cycles). Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

`RelBordism.nonempty_of_sublevel`: let `N` be a manifold without boundary and `f` a smooth function on it with regular value zero and compact sublevel `{f ≤ 0}`. If two relative cycles are embedded with codimension zero in the level `{f = 0}`, and a map from the sublevel to `X` restricts to the given maps and sends the rest of the level to `A`, then the cycles are relatively bordant. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)": "Construct relative cycles and bordisms on pairs and triples; a free boundary face maps into A."

All relative bordisms in which a corner has to be rounded are constructed with this lemma: instead of rounding the corner one cuts out a smooth domain near it.

Not here: the applications: the cylinder and the gluing of two relative bordisms.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing. `RegularValue/Scalar/Sublevel` on main has the manifold structure and is used.
- Q3 Hypotheses: declined — counterexamples for `n = 0`, `X` a point and `A` empty, where one point does not bound. Compact: `f(x) = x` on `ℝ`. Regular value: `f(x) = x²`. `κ ∘ ι` injective: three points mapped to the level `{±1}` of `x² - 1`. `f ∘ κ = 0` near the image: `f = -1` on a circle, whose level is empty. Rest of the level in `A`: one of the two points of the level of `x² - 1`. Compatible with the maps, now for `X` with two components: `x² - 1` as bordism between points in different components. `N` Hausdorff: the interval with a doubled end point bounds three points. Declined: the condition on the derivative of `κ`, which this proof needs for the conclusion that the cycles are smoothly embedded; I have no counterexample.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
