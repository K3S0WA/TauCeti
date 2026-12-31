# Products in generalized cohomology: state on 31 December 2026

GeneralizedCohomology roadmap, 1.4 (G1.4), claim #8537, with the smash product of pointed CW complexes it needs (AlgebraicTopology 4.8). All branches are local. The first six are a chain, each based on the one before, starting from main (addc90d241); the first one waits for nothing.

| Branch (`claude/…`) | Commit | Needs | Proves |
|---|---|---|---|
| smash-product | 6f263e1156 | – | X ∧ Y as a quotient of k(X × Y); smash products preserve pointed homotopy; the smash product of two pointed CW complexes is one |
| smash-monoidal | c61dc88dd8 | smash-product | the pointed homotopy category of CW complexes is symmetric monoidal with unit S⁰; the reduced diagonal |
| smash-suspension | 095afe5731 | smash-monoidal | ΣX ∧ Y ≅ Σ(X ∧ Y) ≅ X ∧ ΣY; the two orders differ by the exchange of coordinates |
| multiplicative-theory | f043edb290 | smash-suspension | the structure; right unit law, interchange, a × σ(b) = (−1)^p σ(a × b) |
| internal-products | ac74975cba | multiplicative-theory | graded ring of a comonoid, module of a comodule, coefficient ring, multiplicative maps |
| cup-products | 1d94f076da | internal-products | X₊ is a pointed CW complex and a cocommutative comonoid; X₊ ∧ Y₊ ≅ k(X × Y)₊; a × b = pr₁^*a ∪ pr₂^*b and a ∪ b = Δ^*(a × b) |
| smash-comparison | 6cb6a6fd15 | smash-product, thom-smash | the smash product with the quotient topology of X × Y: natural continuous bijection, homeomorphism if X × Y is compactly generated |

smash-comparison contains a copy of `Topology/Constructions/SmashSpace.lean` of thom-smash in a commit of its own, to be dropped once thom-smash is on main.

## Conventions

- The reduced suspension has the interval coordinate last, and σ(a) × b = σ(a × b) has no sign. The law a × σ(b) = (−1)^p σ(a × b) is a theorem, along the isomorphism X ∧ ΣY ≅ Σ(X ∧ Y) obtained from the first one by conjugation with the braiding.
- The degree of a product is any n with a proof of p + q = n.
- The theory is called E in docstrings: the lint of the repository refuses the character Ẽ.
- The two topologies: `BasedTopologicalSpace.smash` is a quotient of k(X × Y) and is the one for theories; `SmashSpace` (thom-smash) is a quotient of X × Y and is the one for Thom spaces.

## Remarks

- When #68840 is on main, the import `PointedHomotopyCat.CWComplex` becomes `PointedHomotopyCat.CW.Complex`.
- The unmerged branch cw-pair-quotient also has a CW structure on X₊, as X/∅ in its model of the quotient of a pair. The one of cup-products is on `BasedTopologicalSpace.addBasepoint`, and needs nothing unmerged. The isomorphism of the two is to be added with the unreduced theory.

## Existing elsewhere

In the library formal-math-library/quantum-topology (at cc485809; searched by keyword; no file of it was used):

- `Canon/Topology/Category/CompactlyGenerated/PointedSmash.lean` and `SmashMonoidal.lean`: the smash product of based k-spaces is symmetric monoidal, for continuous maps. So the point-set part of smash-monoidal (exchange, associator, pentagon, hexagon, unit) exists there. Not found there: the CW structure for infinite complexes, homotopy invariance, the structure on the homotopy category of CW complexes.
- `Canon/AlgebraicTopology/Spectrum/Diagram/AbsoluteStable/Generating/FiniteCWSmash.lean`: the smash product of two finite pointed CW complexes is a finite CW complex.
- `Canon/AlgebraicTopology/GeneralizedCohomology/Multiplicative.lean`: a structure `MultiplicativeCohomologyTheory` with internal and relative products and their signs as axioms. No theorem about it was found.
- `Canon/Models/SpectrumSmashPlus.lean`: the smash product of a spectrum with X₊. No comparison of X₊ ∧ Y₊ with (X × Y)₊ and no comonoid structure on X₊ was found.
- `Canon/AlgebraicTopology/KTheory/Graded.lean`: external products of graded K-theory.

On main: `cwComplexKelleyProd` (the CW structure on k(X × Y)), `isPointedCW_pairQuotient`, `CWComplex.sigmaUniv`, `Comod`. They are used and not reproved.

## Open

A proof is known for each of the following.

- E*(X, A) as a module over E*(X) (1.4). The map x ↦ x ∧ [x] from X to X₊ ∧ X/A is constant on A, so it gives the coaction on X/A; counit and coassociativity are checked on points of X. Needs cw-pair-quotient.
- The boundary identities δ(i^*a ∪ b) = (−1)^{|a|} a ∪ δb and δ(b ∪ i^*a) = δb ∪ a (1.4). They follow from the suspension laws once the coaction is compatible with the boundary map X/A → Σ(A₊). On the mapping cone C of A₊ → X₊ the two composites C → X₊ ∧ Σ(A₊) are joined by a homotopy which moves the point of X along the cone line. Needs cw-pair-boundary and reduced-to-unreduced.
- The unique lift (1.5): E*(X ∧ Y) → E*(k(X × Y)) is injective. In the exact sequence of the pair (k(X × Y), X ∨ Y) the restriction to the wedge is surjective in every degree, since pr₁^*a + pr₂^*b restricts to (a, b); so the connecting maps vanish. Needs reduced-pair-sequence.
- E*(Sʳ) as a free module over the coefficient ring on the iterated suspension of 1, and the square zero of the generator of E¹(S¹) (1.6, 1.7).
- Singular cohomology as an example of a multiplicative reduced theory.

Not started: relative products Eᵖ(X, A) × E^q(Y, B) → E^{p+q}(X × Y, A × Y ∪ X × B) for CW pairs, for which X/A ∧ Y/B ≅ k(X × Y)/(A × Y ∪ X × B) is needed; (U × V)⁺ ≅ U⁺ ∧ V⁺ for one-point compactifications; the splitting of X × Y after one suspension.
