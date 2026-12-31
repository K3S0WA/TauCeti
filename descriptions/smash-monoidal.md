Title: feat: the pointed homotopy category of CW complexes is symmetric monoidal

**WAITING** for the branch `claude/smash-product`, whose commit comes first in this one.

Roadmap: GeneralizedCohomology

This PR makes the smash product a symmetric monoidal structure on the pointed homotopy category of pointed CW complexes. It is a prerequisite of `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)": the laws "associativity, unit, interchange, graded symmetry" of a multiplicative theory are stated along the associator, the unitors and the braiding, and "Internal cup is pullback by the reduced diagonal."

- `smash.swap`, `smash.assoc`, `smash.assocInv` in `TauCeti.BasedTopologicalSpace`: the exchange of factors and the associator, for all based spaces, with the hexagon and pentagon identities.
- `smash.sphereZeroLeft` and `smash.sphereZeroLeftInv`: the isomorphism `S⁰ ∧ X ≅ X` for compactly generated `X`.
- instances `MonoidalCategory` and `SymmetricCategory` on `TauCeti.PointedCWHomotopyCat`, with unit the pointed `0`-sphere, and formulas for the structure maps on representatives.
- `TauCeti.PointedCWHomotopyCat.diagonal`: the reduced diagonal, with its naturality, cocommutativity and coassociativity.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no monoidal structure on a homotopy category of spaces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `smash`, `MonoidalCategory` with `Homotopy`, `SymmetricCategory`; in open PRs: "smash". `TauCeti.CategoryTheory.Quotient.Monoidal` puts a monoidal structure on a quotient category; it does not apply directly, since `PointedCWHomotopyCat` is a full subcategory of a quotient of all based spaces, on which the smash product is not unital. The library `formal-math-library/quantum-topology` has the symmetric monoidal structure on the category of based k-spaces and continuous maps (`library/Canon/Topology/Category/CompactlyGenerated/SmashMonoidal.lean`), so symmetry and associativity before passing to homotopy classes are known there. The reduced diagonal of a pointed space is defined there in `library/Canon/AlgebraicTopology/KTheory/Graded.lean` (`smashDiagonal`). I found no structure on the homotopy category of CW complexes there. No code of it was used.
- Q3 Hypotheses: checked — compact generation of `X` is kept in `smash.sphereZeroLeftInv`: `S⁰ ∧ X` is always compactly generated, so for other `X` the bijection `S⁰ ∧ X → X` has no continuous inverse. It is also kept in `smash.diagonal`: let `X` be an uncountable set with a point `∞` whose neighbourhoods are the cocountable sets that contain it, all other points being isolated, one of them the basepoint. Its compact subsets are finite, so `k(X × X)` and `X ∧ X` are discrete, and the injective map `x ↦ x ∧ x` is not continuous. The associator, its inverse and the braiding need no hypothesis.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines. The two instances are longer; each of their fields is a short proof.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
