WAITING FOR: #76512 (pair-connecting), #76296, #76349 and claude/reduced-mapping-cone-cw, and #68840 (which moves the pointed CW modules imported here), all on main. Delete this line before opening.
Title: feat: the exact sequence of a CW pair in a reduced theory

Roadmap: GeneralizedCohomology

This PR proves that for a CW complex `X` based at a `0`-cell and a subcomplex `A` containing the basepoint, the sequence `Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A) → Eⁿ⁺¹(X/A) → Eⁿ⁺¹(X)` of a reduced cohomology theory is exact, and the same for homology. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.3 Cofibers and open covers (G1.3)": "for a CW pair it agrees with the pair sequence under the pair-to-mapping-cone comparison". It is also the exactness needed for the functor from reduced to relative theories in 1.2: "Construct inverse functors between the reduced and relative axiomatic theories and their natural isomorphisms."

- `ReducedCohomologyTheory.pairδ`, `ReducedHomologyTheory.pairδ`: the connecting maps, made of the suspension isomorphism and the connecting morphism `X/A ⟶ ΣA`, with no sign.
- `ReducedCohomologyTheory.exact_pairSequence`, `ReducedHomologyTheory.exact_pairSequence`: exactness at the three middle terms.
- `ReducedCohomologyTheory.exact_mappingCone`: `Eⁿ(ΣX) → Eⁿ(C_f) → Eⁿ(Y)` is exact for a cellular based map.
- `Hom.pairδ_comm`: a morphism of theories commutes with the connecting maps.
- `ComposableArrows.exact_mk₂_of_iso`: exactness of a composable pair is transported along isomorphisms of the three objects.

Not here: the Puppe sequence of an arbitrary pointed map; relative groups.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no reduced theories and no Puppe sequence. `exact_mk₂_of_iso` is `ComposableArrows.exact_of_iso` for `isoMk₂`, with the two squares as hypotheses.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the axiom of `ReducedCohomologyTheory` is exactness at `Eⁿ(X)` only. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and `pairδ`, `exact_pairSequence` and `exact_mappingCone` on main. #75772 (open) proves that based homotopy classes of maps out of the Puppe sequence of a based map are exact; this PR is about an arbitrary reduced theory, whose axiom is exactness for CW pairs. The mapping cone, its CW structure and the connecting morphism `X/A ⟶ ΣA` are those of the prerequisites. The homology statements are deduced from cohomology with values in the opposite category.
- Q3 Hypotheses: declined — the basepoint must lie in `A` for `A` to be a pointed complex. Declined: `exact_mappingCone` is stated for cellular maps, since the CW structure on the mapping cone is made for those; I have no counterexample without this. The category only has zero morphisms.
- Q4 Section variables: checked — the CW structures of `X` are used by every declaration of their section.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
