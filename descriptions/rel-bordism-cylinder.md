Title: feat: homotopic relative cycles are relatively bordant
WAITING on `claude/rel-bordism-sublevel`, `claude/collar-extend`, `claude/codim-zero-embedding` and `claude/glue-regular-value`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

Relative cycles that are homotopic through maps of pairs are relatively bordant (`RelBordism.nonempty_of_homotopy`); so are diffeomorphic ones, and a cycle is bordant to itself (`nonempty_refl`). Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)": "Prove invariance under changing a relative representative by an allowed collar homotopy", with "Collar homotopies fix boundary values and give equivalent relative representatives." For `nonempty_refl` the target is "2.4 Collared witnesses (B1.2)": "Prove reflexivity, symmetry and transitivity by these witnesses, including their relative versions." The homotopies here may also move the boundary inside `A`.

The cylinder on a manifold `M` with boundary has corners. The proof avoids them: `M` lies with codimension zero in a closed manifold `P`, its double, which has a retraction `ρ` to `M` and a smooth function `β ≥ 0` that is zero near `M` (`RelBordismCycle.exists_closed_hull`). The bordism is `{(y, τ) | τ² + β y ≤ 1}` in `P × ℝ`. It contains the two ends of the cylinder in its boundary, and the rest of the boundary is sent by `ρ` to `∂M`.

Not here: transitivity; collar homotopies as data of a witness.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — `nonempty_of_homotopy`, the homotopy stays in `A` on the boundary: for `([0, 1], {0, 1})` the identity and a constant map of `[0, 1]` are homotopic, but the boundary of the first is not zero over `A`. Without a homotopy: points in different components of `X`. `nonempty_of_diffeomorph` without the diffeomorphism: a point and the empty cycle. In `nonempty_of_rounded_cylinder` the condition that the rest goes to `A` has the counterexample `P` a point, `β = 0`, one of the two ends, and `A` empty; `β < 1` on the cycles and the regular value `1` together: `P` a point and `β = 1`, where the sublevel is one point.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
