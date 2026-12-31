Title: feat: cup products and cross products on the cohomology of CW complexes

**WAITING** for the branch `claude/internal-products`, whose commits come first in this one.

Roadmap: GeneralizedCohomology

This PR applies a multiplicative reduced theory to spaces without basepoint, through the space `X₊` with a disjoint basepoint. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)", its API: "The cup product, the pullback of the external product along the reduced diagonal, makes `E*(X)` a graded-commutative algebra over the coefficient ring `E*(*)`, naturally in X."

- `TauCeti.BasedTopologicalSpace.isPointedCW_addBasepoint`: `X₊` is a pointed CW complex if `X` is a Hausdorff CW complex.
- `TauCeti.PointedCWHomotopyCat.addBasepointTensorIso`: `X₊ ∧ Y₊ ≅ k(X × Y)₊`.
- instances: `X₊` is a cocommutative comonoid for the smash product, and `X₊ → Y₊` is a map of comonoids for every continuous `X → Y`. Hence `gRing`, `cup_comm` and `pullRingHom` of the previous branch apply: `E*(X₊)` is a graded commutative ring, naturally in `X`.
- `MultiplicativeStructure.prodCross`: the cross product `Eᵖ(X₊) × E^q(Y₊) → E^{p+q}(k(X × Y)₊)`. `MultiplicativeStructure.prodCross_eq_cup`: `a × b = pr₁^* a ∪ pr₂^* b`. `MultiplicativeStructure.pull_addBasepointDiag_prodCross`: `a ∪ b = Δ^*(a × b)`.
- `IsClosed.uCompactlyGeneratedSpace`: a closed subspace of a compactly generated space is compactly generated.

Not here: `E*(X₊)` as an algebra over the coefficient ring; the cohomology of pairs and the module `E*(X, A)` over `E*(X)`; the statement for the unreduced theory of a reduced theory.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Searched Mathlib for closed subspaces of `UCompactlyGeneratedSpace`: not there.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — `X₊` is `BasedTopologicalSpace.addBasepoint` on main, and the disjoint union of CW complexes is `CWComplex.sigmaUniv`; both are used. Searched on main: `addBasepoint`, `isPointedCW`, `UCompactlyGeneratedSpace` with `Closed`; in open PRs: "smash", "CompactlyGenerated", "addBasepoint", "disjoint basepoint". In the library `formal-math-library/quantum-topology` I found no comparison of `X₊ ∧ Y₊` with `(X × Y)₊` by keyword.
- Q3 Hypotheses: checked — the Hausdorff hypothesis in `isPointedCW_addBasepoint` is kept, since a pointed CW complex is Hausdorff by definition. In `IsClosed.uCompactlyGeneratedSpace` the subspace must be closed: an uncountable set with one point `∞` whose neighbourhoods are the cocountable sets that contain it, all other points being isolated, is completely regular, hence a subspace of its Stone–Čech compactification; its compact subsets are finite and it is not discrete, so it is not compactly generated.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 35 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
