Title: feat: excision for unoriented bordism
WAITING on `claude/rel-bordism-group` and `claude/rel-bordism-cut`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

If a space `X` is the union of the interiors of `A` and `B`, the inclusion of `B` induces an isomorphism `𝔑ₙ(B, A ∩ B) ≃ 𝔑ₙ(X, A)`. There is no other condition on `X`, `A` or `B`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "pair/triple long exact sequences, excision and Mayer–Vietoris with their actual witness maps", and "Excision, disjoint unions and filtered CW continuity preserve the actual representative comparisons."

- `RelBordismGroup.mapSubtype_bijective` and `excisionEquiv`: excision, for the homomorphism `mapSubtype B A` induced by the inclusion, which is defined with the groups and is natural.
- `mapSubtype_compl_bijective`: a subset `U` whose closure lies in the interior of `A` can be removed.

This is Conner and Floyd, *Differentiable Periodic Maps*, Chapter I, (5.7), in the unoriented version of §8.

Not here: Mayer–Vietoris, disjoint unions, CW continuity.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing. Excision on main is for singular homology.
- Q3 Hypotheses: checked — the interiors cover: `X = ℝ`, `A = (-∞, 0]`, `B = (0, ∞)` in degree zero, where `𝔑₀(X, A) = 0` and `𝔑₀(B, ∅) ≠ 0`. `closure U ⊆ interior A`: the same with `U = A`.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
