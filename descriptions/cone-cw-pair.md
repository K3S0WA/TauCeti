WAITING FOR: claude/reduced-to-unreduced, claude/reduced-mapping-cone-cw, claude/cw-pair-boundary on main. Delete this line before opening.
Title: feat: the cone on a pointed CW complex as a CW pair

Roadmap: GeneralizedCohomology

For a pointed CW complex `X` this PR constructs the CW pair `(CX, X)` of the reduced cone and its base, functorial in based maps, and computes its boundary map: followed by `Σ(X₊) ⟶ ΣX` it is the class of the isomorphism `CX/X ≅ ΣX`, `(t, x) ↦ [x, 1 - t]`. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms." It is a prerequisite: the suspension isomorphism of the reduced theory of an unreduced one uses this pair, and the computation fixes its sign.

- `CWPair.cone`, `CWPair.coneCollapse`: the pair and the natural map `(CX, X) ⟶ (ΣX, *)`; it induces an isomorphism of quotients (`isIso_quotient_map_coneCollapse`).
- `CWPair.boundary_cone`: the computation of the boundary map.
- `CWPair.exists_map_cone`: every CW pair `(X, A)` maps to `(C(A₊), A₊)` by a map which on `A` is the inclusion.
- `BasedTopologicalSpace.reducedMappingCone.homotopicRel_id_const`: the reduced cone is contractible relative to its basepoint.
- `CWPair.fullyFaithfulPointed`: based maps are the maps of pairs `(X, *) ⟶ (Y, *)`.

Not here: cohomology theories.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no reduced cone of a based space.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the reduced cone is the reduced mapping cone of the identity, and its CW structure is that of the mapping cone of a cellular map; no second cone is defined. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "cone" in `Topology/Homotopy` and `AlgebraicTopology/Homotopy` on main.
- Q3 Hypotheses: declined — the contraction holds for all based spaces. For the pair the CW hypothesis is part of the statement. In `exists_map_cone` it gives the homotopy extension property; I have no counterexample without it for this statement.
- Q4 Section variables: checked — no unused variables.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines. The proof of `boundary_cone` uses private lemmas.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
