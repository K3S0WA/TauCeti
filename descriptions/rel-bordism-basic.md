Title: feat: define relative cycles and relative bordisms

Roadmap: TangentialBordism

This PR defines relative cycles for a pair `(X, A)` and relative bordisms between them, for unoriented smooth manifolds and any subset `A` of a space `X`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)": "Construct relative cycles and bordisms on pairs and triples; a free boundary face maps into A. Keep face intersections and map restrictions in the witness."

- `RelBordismCycle n X A`: a compact smooth Hausdorff `n`-manifold with boundary and a continuous map to `X` that sends the boundary into `A`. The model is `borderedModel n`: the half-space for `n > 0`, and `ℝ⁰` for `n = 0`, since `𝓡∂ 0` does not exist. Operations: `empty`, `sum`, `map`, `boundary` (a `BordismCycle` over `A`), and `ofBordismCycle` for closed manifolds.
- `RelBordism s t`: a compact smooth manifold `W` with smooth boundary, a map to `X`, and a smooth embedding of `s.M ⊕ t.M` of codimension zero in `∂W`, compatible with the maps, such that the rest of `∂W` goes to `A`. This is the relation of Conner and Floyd, *Differentiable Periodic Maps*, Chapter I, §4 (p. 10) and §8 (p. 18), where two cycles are bordant if their disjoint union bounds.
- `RelBordism.freeFace`: the part of `∂W` outside the interiors of the two cycles. It goes to `A` (`mapsTo_freeFace`) and meets the cycles exactly in their boundaries (`freeFace_inter_range_incl`). For `A` empty there is no free face (`freeFace_eq_empty`).
- `congr`, `symm`, `sum`, `map`, and `absorbRight`: an end that goes to `A` becomes part of the free face. `ofBordism`: a bordism of closed manifolds is a relative bordism.
- `RelBordismCycle.isSmoothEmbedding_sumMap`, a helper: two smooth embeddings of codimension zero of relative cycles define one of the disjoint union. That the disjoint union of two immersions with a common complement is an immersion is proved in general in formal-math-library/quantum-topology (`EmbeddingAux.isImmersionOfComplement_sumMap`); here only this case is proved, from the local diffeomorphisms `Sum.inl` and `Sum.inr` on main.

The manifold `W` has no corners. The conventions of the roadmap describe relative bordisms with "an additional face mapping into A, collars along every face and compatible corner intersections". Here the corner between the cycles and the free face is rounded, as in Conner and Floyd, so the definition needs only manifolds with smooth boundary. The intersection of the faces is kept as a theorem: the free face meets each cycle exactly in its boundary (`freeFace_inter_range_incl`). A comparison with bordisms with corners is not here; it is not needed for the groups or the exact sequences.

Not here: that a relative cycle is bordant to itself and that the relation is transitive (both need collars, and are the next PRs), the groups, tangential structures.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well. For `isSmoothEmbedding_sumMap`: looked for `IsImmersion.sum` and `IsSmoothEmbedding.sum`; Mathlib has the inclusions of the summands but not the map of disjoint unions.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — `mapsTo_boundary` in a cycle: without it the boundary is no cycle over `A`. `IsSmoothEmbedding` in a bordism: for `n = 0` without injectivity three points would bound over a point. `absorbRight`, goes to `A`: for `A` empty and `X` a point, the interval is a bordism between two points, and a point does not bound. `freeFace_eq_empty`, `A` empty: the interval `[0, 1]` as a bordism from a point to the empty cycle for `A = X`.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
