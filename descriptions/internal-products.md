Title: feat: internal products and the coefficient ring of a multiplicative theory

**WAITING** for the branch `claude/multiplicative-theory`, whose commits come first in this one.

Roadmap: GeneralizedCohomology

This PR derives the graded rings and modules of a multiplicative reduced cohomology theory. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)": "Internal cup is pullback by the reduced diagonal. Define the graded coefficient ring, module actions and change-of-ring/theory maps on these actual carriers."

All statements are for a comonoid `C` for the smash product, in the pointed homotopy category of CW complexes, and a comodule `N` over it. This covers the unit `S⁰` with its coaction on every `N`, and spaces with a disjoint basepoint with their diagonal (the subject of the next branch).

In `TauCeti.ReducedCohomologyTheory.MultiplicativeStructure`:

- `cup`, `act`: the product `a ∪ b = Δ^*(a × b)` on `E*(C)` and the product `a · x = ρ^*(a × x)` on `E*(N)`; unit laws, associativity, `cup_comm`: `a ∪ b = (-1)^{pq} b ∪ a` if `C` is cocommutative.
- `gRing`, `gModule`, `ring`: the graded ring `E*(C)`, the graded module `E*(N)` over it, and the ring `⨁ₙ Eⁿ(C)`. `pullRingHom`: a map of comonoids induces a ring homomorphism.
- `coefficientRing`, `coefficientModule`: the ring `E*(S⁰)` and its action on `E*(X)` for every pointed CW complex `X`. `pull_act_unitComod`: pullbacks are linear over it.
- `Preserves`: multiplicative maps of theories; `Preserves.map_act`: they commute with the products.

`gRing` and `gModule` are definitions and not instances, since they depend on the multiplicative structure.

Not here: the isomorphism of `E*(S⁰)` with the cohomology of a point for the unreduced theory, modules over a module theory, relative products.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. `ComonObj`, `IsComonHom`, `DirectSum.GRing` and `DirectSum.Gmodule` are Mathlib's.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — comodules are `TauCeti.Comod` on main. Searched on main: `Multiplicative`, `cup`, `GRing`, `Comod`; in open PRs: "smash", "multiplicative cohomology", "cup product", "cross product". In the library `formal-math-library/quantum-topology` cup products are axioms of `MultiplicativeCohomologyTheory`; I found no ring constructed from external products there.
- Q3 Hypotheses: checked — cocommutativity is kept in `cup_comm`: `C = S⁰ ∨ S² ∨ S² ∨ S⁴` is a comonoid with `Δ(x) = x ∧ e + e ∧ x` on the two spheres `S²` and `Δ(x) = x ∧ e + e ∧ x + j(x)` on `S⁴`, where `e` is the point of `S⁰` other than the basepoint and `j : S⁴ ≅ S² ∧ S² → C ∧ C` smashes the first `S²` with the second. In its integral cohomology the generators `a`, `b` of degree 2 satisfy `a ∪ b ≠ 0` and `b ∪ a = 0`.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
