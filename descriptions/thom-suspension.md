Title: feat: the Thom space of a bundle plus a trivial bundle is a suspension

**WAITING** for the branch `claude/thom-map`, whose three commits come first in this one.

Roadmap: GeneralizedCohomology

This PR identifies `Th(ℝʳ ⊕ E)` with `Σʳ Th(E)`, over any base. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "4.2 Thom spaces and their comparisons (G4.2)": "`Th(ε^r⊕ξ)≃S^r∧Th ξ=Σ^rTh ξ`".

- `TauCeti.thomSpaceTrivialProdHomeomorph`: `Th(ℝ ⊕ E) ≃ₜ Σ Th(E)`, with the class of `(t, v)` corresponding to `[([v], (1 + t) / 2)]`.
- `TauCeti.thomSpaceTrivialProdHomeomorph_naturality`: it is natural in norm-preserving maps, over any maps of the bases.
- `TauCeti.discBundleTrivialProdHomeomorph`, `TauCeti.mem_sphereBundle_trivial_prod_iff`: the underlying identification of the unit disc bundle of `ℝ ⊕ E` with `D(E) × I`, and of its sphere bundle.
- `TauCeti.thomSpaceTrivialPiProdIso`: `Th(ℝʳ ⊕ E) ≅ Σʳ Th(E)` as based spaces, with its values for `r = 0` and `r + 1`.
- `TauCeti.BasedTopologicalSpace.isoOfHomeomorph` and `TauCeti.BasedTopologicalSpace.iteratedReducedSuspension` support the last item.

Conventions: the suspension is `TauCeti.ReducedSuspension` on main, a quotient of `X × I`, so the suspension coordinate is on the right and runs from `0` to `1`; the trivial summand is on the left. The direct sum is Mathlib's fibrewise product, so its norm is the maximum norm.

Not here: the Euclidean norm on the direct sum, and naturality of the iterated form.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has neither Thom spaces nor reduced suspensions.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `thomSpace`, `Thom space`, `smash`, `radialMap`, `ReducedSuspension`, `OnePoint`; in open PRs: "Thom space", "thomSpace", "Thom/Space.lean", "Thom collapse", "smash product", "one-point compactification bundle". No iterated suspension functor on based spaces and no isomorphism from a homeomorphism were found. The library `formal-math-library/quantum-topology` proves that the Thom space of a trivial bundle with fibre `V`, in its model by a mapping cone, is pointed homotopy equivalent to `B₊ ∧ OnePoint V` (`library/Canon/Lemmas/FoundationalLemmas/Thom/TrivialBundle.lean`); I found no statement there for a trivial bundle plus an arbitrary one.
- Q3 Hypotheses: declined for continuity of the projection of `E` — it is used for the inverse map, and it holds for every bundle; I have no counterexample. There is no condition on the base, no linear structure on the fibres, and no condition on the topology of the fibres.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
