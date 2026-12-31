Title: feat: the free face of a relative bordism
WAITING on `claude/rel-bordism-trans` and `claude/bordism-trans`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR proves the three geometric facts behind the exact bordism sequence of a pair. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Construct boundary Ω_n(X,A)→Ω_(n−1)(A), pair/triple long exact sequences, excision and Mayer–Vietoris with their actual witness maps."

- `RelBordism.exists_bordant_map`: if a closed manifold over `X` bounds relative to `A`, it is bordant to a closed manifold over `A`, namely the free face.
- `RelBordism.bordant_boundary_empty`: if a relative cycle bounds, its boundary is null-bordant over `A`. The null-bordism is the free face, enlarged by a collar. For `A` empty, `bordant_empty` says that a closed manifold that bounds in the relative sense bounds.
- `RelBordismCycle.exists_relBordant_ofBordismCycle`: a relative cycle with null-bordant boundary over `A` is relatively bordant to a closed manifold, obtained by gluing.
- `RelBordism.restrictLeft`: an end that is a closed manifold can be replaced by a part of codimension zero if the rest goes to `A`.

The free face is a closed subset of the closed manifold `∂W`. Instead of an atlas on it the proof uses a slightly larger regular sublevel in `∂W`, which contains a collar of the cycle, and pushes the collar back.

Not here: the boundary homomorphism, which is the next PR.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — `exists_bordant_map` and `bordant_boundary_empty`, the relative bordism: a point for `A` empty; the interval for `([0, 1], {0, 1})`, whose boundary is not zero over `A`. `exists_relBordant_ofBordismCycle`, null-bordant boundary: the same interval, since the boundary of a closed manifold is empty and bordism preserves the class of the boundary. `restrictLeft`, the rest goes to `A`: two points over a point with `A` empty, restricted to one of them.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
