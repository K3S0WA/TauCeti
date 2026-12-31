WAITING FOR: claude/brown-representability and claude/brown-mayer-vietoris on main. Delete this line before opening.
Title: feat: reduced cohomology theories are representable on connected complexes

Roadmap: GeneralizedCohomology

This PR applies Brown's theorem to reduced cohomology theories. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "3.1 Brown on arbitrary CW (G3.1)", claim TauCetiRoadmap#10420: the theory is represented on connected CW complexes, and the representing spaces are natural in the theory.

- `ReducedCohomologyTheory.exists_universal`: for a reduced cohomology theory `E` with values in abelian groups and a degree `q` there are a connected pointed CW complex `K` and a class `u ∈ E^q(K)` such that `f ↦ f^*(u)` is a bijection `[X, K]_* → E^q(X)` for every connected pointed CW complex `X`.
- An instance: the functor `X ↦ E^q(X)` to sets, `connectedFunctor`, is representable.
- `existsUnique_map_universal`: a morphism of theories gives a unique pointed homotopy class of maps between the representing complexes which is compatible with the universal classes.

Not here: the representation on all pointed CW complexes by `ΩK_(q+1)`, and that the bijection is additive.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no reduced cohomology theories of spaces and no Brown representability. Searched `EilenbergSteenrod` and `Brown`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — none. Searched `ReducedCohomologyTheory` on main, and "reduced cohomology theory" and "representable cohomology" in the open PRs.
- Q3 Hypotheses: checked — connectedness cannot be dropped: a connected complex `K` receives one class of based maps from `S⁰`, while `H̃⁰(S⁰) = ℤ`. In `existsUnique_map_universal` the class `u` is not assumed to be universal.
- Q4 Section variables: checked — no unused ones.
- Q5 Proofs of at most 50 lines: checked — each has at most 3 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
