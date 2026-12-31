Title: feat: smash products and the Thom space of an external direct sum

**WAITING** for the branch `claude/thom-map`, whose three commits come first in this one.

Roadmap: GeneralizedCohomology

This PR defines the smash product of two pointed spaces and identifies the Thom space of an external direct sum with it. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "4.2 Thom spaces and their comparisons (G4.2)": "External products satisfy `Th(ξ⊠η) ≃ Th ξ ∧ Th η`, naturally and coherently." Coherence is not here.

- `TauCeti.SmashSpace`: `X ∧ Y = (X × Y) / ({x₀} × Y ∪ X × {y₀})`, with its universal property (`lift`), functoriality (`map`) and symmetry (`swap`). It is a pointed quotient of a pair, in the same form as `TauCeti.ReducedSuspension`.
- `TauCeti.thomSpaceExternalProdMap`: for bundles `E → B` and `E' → B'`, the map `Th(E ⊠ E') → Th(E) ∧ Th(E')`, `[(v, w)] ↦ [[v], [w]]`. It is a continuous bijection for bundles with continuous projections, with no further condition on the spaces.
- `TauCeti.thomSpaceExternalProdHomeomorph`: it is a homeomorphism if `Th(E)` and `D(E')` are locally compact. For finite rank this covers a compact Hausdorff base `B` and a locally compact base `B'`, by `TauCeti.compactSpace_thomSpace`, `TauCeti.t2Space_thomSpace` and `TauCeti.FiberBundle.locallyCompactSpace_totalSpace`.
- `TauCeti.thomSpaceExternalProdMap_naturality`: the comparison map is natural in norm-preserving maps of both factors, over any maps of the bases.

The external sum is the fibrewise product of the pullbacks to `B × B'`, with the maximum norm on its fibres.

Not here: associativity of the smash product, which fails for the quotient topology in general; associativity and symmetry of the comparison map; the comparison of `X ∧ S¹` with the suspension.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no smash product of topological spaces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `thomSpace`, `Thom space`, `smash`, `radialMap`, `ReducedSuspension`, `OnePoint`; in open PRs: "Thom space", "thomSpace", "Thom/Space.lean", "Thom collapse", "smash product", "one-point compactification bundle". Main has smash powers of one space (`TauCeti.Topology.Category.TopPair.FatWedge`), and no smash product of two spaces. The library `formal-math-library/quantum-topology` defines a smash product of pointed spaces and proves that the one of two one-point compactifications is the one-point compactification of the product, for Hausdorff spaces with locally compact product (`library/Canon/Lemmas/Topology/OnePointSmash.lean`). It also proves that the Thom space of a trivial bundle with fibre `V`, in its model by a mapping cone, is pointed homotopy equivalent to `B₊ ∧ OnePoint V` (`library/Canon/Lemmas/FoundationalLemmas/Thom/TrivialBundle.lean`). I found no Thom space of an external sum there.
- Q3 Hypotheses: declined for the two local compactness hypotheses — a product of quotient maps need not be a quotient map without them, but I have no counterexample among Thom spaces. Continuity of the two projections: declined — used for the inverse on disc bundles, and it holds for every bundle.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 45 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
