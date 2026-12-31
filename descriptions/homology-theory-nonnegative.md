Title: feat: homology theories that vanish in negative degrees
WAITING on `claude/unreduced-homology`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

Bordism and many other homology theories are defined in degrees `n ≥ 0` only, while `UnreducedHomologyTheory` has a functor for every integer. This PR extends such functors by zero. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Its API includes: Boundary is natural for pair maps and is the connecting homomorphism in the pair and triple sequences." It is a prerequisite for the statement that bordism is a homology theory.

- `UnreducedHomologyTheory.extendByZero`: functors `Fₙ` on CW pairs and connecting maps `Fₙ₊₁(X, A) ⟶ Fₙ(A)` for natural numbers `n`, that satisfy the axioms, and for which `F₀(X) ⟶ F₀(X, A)` is an epimorphism, form a homology theory with values in an abelian category.
- `UnreducedHomologyTheory.extendE`, `extendδ`, with `extendE_natCast`, `extendδ_natCast`, `isZero_extendE_of_neg`: its functors and connecting maps. The bodies are exposed, since the types of later statements depend on the values.

Not here: cohomology theories; reduced theories.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib's `TopPair.HomologyPretheory` has no such construction. Searched for extension by zero of functors and connecting maps.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the open PRs for homology theories and extension by zero: nothing of this kind.
- Q3 Hypotheses: checked — the epimorphism in degree zero is needed: it is exactness of `E₀(X) → E₀(X, A) → E₋₁(A)` with `E₋₁ = 0`, so it holds in every theory that vanishes in degree `-1`.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
