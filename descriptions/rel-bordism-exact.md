Title: feat: the exact unoriented bordism sequence of a pair
WAITING on `claude/rel-bordism-group` and `claude/rel-bordism-boundary`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR constructs the boundary homomorphism `𝔑ₙ₊₁(X, A) → 𝔑ₙ(A)` and proves that the long sequence of a pair is exact, for any subset `A` of a space `X`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Construct boundary Ω_n(X,A)→Ω_(n−1)(A), pair/triple long exact sequences", "Boundary is natural for pair maps and is the connecting homomorphism in the pair and triple sequences", and the check "for (X,empty), it is the absolute group."

- `RelBordismGroup.boundary` takes the class of a relative cycle to the class of its boundary. `boundary_map`: it is natural.
- `exact_map_ofAbsolute`, `exact_ofAbsolute_boundary`, `exact_boundary_map`: exactness at `𝔑ₙ(X)`, `𝔑ₙ₊₁(X, A)` and `𝔑ₙ(A)`. `ofAbsolute_surjective`: the end of the sequence in degree zero.
- `emptyEquiv`: the groups of `(X, ∅)` are those of `X`.

This is Conner and Floyd, *Differentiable Periodic Maps*, Chapter I, (5.6), in the unoriented version of §8.

Not here: the sequence of a triple, excision and Mayer–Vietoris (separate PRs); signs, which need orientations.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — the exactness theorems have no hypotheses. `ofAbsolute_surjective` is for degree zero only: in degree one the class of the interval for `([0, 1], {0, 1})` has nonzero boundary. `RelBordant.boundary`, the relative bordism: the same interval and the empty cycle.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
