Title: feat: the smash product of pointed CW complexes

Roadmap: GeneralizedCohomology

This PR defines the smash product of two based spaces, with the compactly generated topology on the product, and proves that the smash product of two pointed CW complexes is a pointed CW complex. It is a prerequisite of `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)": "A multiplicative theory includes natural biadditive maps `Ẽᵖ(X) × Ẽᑫ(Y) → Ẽ^(p+q)(X∧Y)`". The topology is the one asked for in the conventions of that file: "Its products are CW products in the compactly generated category of AlgebraicTopology Stage 4.8, with k the coreflection".

- `TauCeti.KelleyProd`: the product `k(X × Y)` of two spaces, with the continuity of maps into it. `KelleyProd.isQuotientMap_map_left` and `KelleyProd.isQuotientMap_map_right`: the product with a fixed space preserves quotient maps out of compactly generated spaces.
- `TauCeti.BasedTopologicalSpace.smash`: the quotient of `k(X × Y)` by the wedge, as a pointed quotient of a pair, with its universal property (`smash.lift`, `smash.hom_ext`) and functoriality (`smash.map`).
- `TauCeti.BasedTopologicalSpace.homotopicRel_smash_map`: smash products of based maps preserve pointed homotopy.
- `TauCeti.BasedTopologicalSpace.isPointedCW_smash`: the smash product of two pointed CW complexes is a pointed CW complex, with no finiteness or countability hypothesis.

Not here: symmetry, associativity and the unit; the comparison with the quotient of the ordinary product `X × Y`.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has the category `CompactlyGenerated`, but no smash product of spaces. That the product with a fixed space preserves quotient maps is deduced from the statement for `CompactlyGenerated` on main (`IsQuotientMap.whiskerRight`).
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `smash`, `Smash`, `kelleyProd`, `wedgeLocus`, `CompactlyGenerated`; in open PRs: "smash", "CompactlyGenerated". The CW structure on `k(X × Y)` is `cwComplexKelleyProd` on main, and the one on the quotient is `isPointedCW_pairQuotient`; both are used. Main has smash products of pointed types (`TauCeti.CategoryTheory.Category.Pointed.Smash.Basic`) and of pointed simplicial sets (`TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic`), and smash powers of one space with the ordinary product topology (`TauCeti.Topology.Category.TopPair.FatWedge`), no smash product of two spaces. The smash product as a quotient of the ordinary product, `SmashSpace`, is in preparation for Thom spaces (not yet a pull request); in that topology the product of two CW complexes need not be a CW complex. The library `formal-math-library/quantum-topology` has the smash product of based k-spaces as a symmetric monoidal category (`library/Canon/Topology/Category/CompactlyGenerated/PointedSmash.lean`, `SmashMonoidal.lean`), and the CW structure for the smash product of two finite pointed CW complexes (`library/Canon/AlgebraicTopology/Spectrum/Diagram/AbsoluteStable/Generating/FiniteCWSmash.lean`). I found no CW structure for infinite complexes there. No code of it was used.
- Q3 Hypotheses: checked — compact generation of the source `A` is kept in `KelleyProd.isQuotientMap_map_left` and `KelleyProd.isQuotientMap_map_right`: let `A` be an uncountable set with a point `∞` whose neighbourhoods are the cocountable sets that contain it, all other points being isolated. Its compact subsets are finite, so `k(A)` is discrete. Collapsing the isolated points to one point is a quotient map `A → B` onto a space with two points, which is compactly generated and not discrete, so with `X` a point the conclusion fails. The same space `A` shows that compact generation of the source is needed in `KelleyProd.continuous_mk` (the identity and the map to a point give `A → k(A)`) and in `smash.continuous_mk` (the identity and the constant map to the point of `S⁰` other than the basepoint give `A → A ∧ S⁰ = k(A)`). In `isPointedCW_smash` both spaces must be CW complexes: `X ∧ S⁰` has the compactly generated topology of `X`, so for `Y = S⁰` and `X` a compact Hausdorff space the conclusion says that `X` is a pointed CW complex.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 45 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
