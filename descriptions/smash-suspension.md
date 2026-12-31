Title: feat: suspension coordinates in smash products

**WAITING** for the branch `claude/smash-monoidal`, whose commits come first in this one.

Roadmap: GeneralizedCohomology

This PR moves the suspension coordinate out of either factor of a smash product. It is what is needed to state the suspension laws of `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.4 External and internal products (G1.4)": "σ(a)×b=σ(a×b) and a×σ(b)=(-1)^p σ(a×b) for |a|=p, after the displayed sphere/block permutations".

- `TauCeti.PointedCWHomotopyCat.suspTensorIso`: `ΣX ∧ Y ≅ Σ(X ∧ Y)`, `[x, t] ∧ y ↦ [x ∧ y, t]`, natural in both variables (`suspTensorIso_hom_naturality`).
- `TauCeti.PointedCWHomotopyCat.tensorSuspIso`: `X ∧ ΣY ≅ Σ(X ∧ Y)`, the first one conjugated by the braiding.
- `TauCeti.PointedCWHomotopyCat.suspTensorIso_hom_comp_map_tensorSuspIso_hom`: the two orders of moving both coordinates out of `ΣX ∧ ΣY` differ by `suspensionSwap`, the exchange of the two coordinates of a double suspension.

The maps are first constructed for based spaces, in `TauCeti.Topology.Category.BasedTopologicalSpace.SmashSuspension`.

Not here: the isomorphism `X ∧ S¹ ≅ ΣX`, and the degree of the exchange of coordinates.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no reduced suspension of spaces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. Searched on main: `ReducedSuspension`, `suspension` with `smash`; in open PRs: "smash". In the library `formal-math-library/quantum-topology` I searched for suspensions in the files on smash products and found no comparison of this form.
- Q3 Hypotheses: declined for compact generation of the suspended factor in `smash.suspLeft` — the construction multiplies the quotient map onto `ΣX` with `Y`, and I have no counterexample without it. The inverse map needs no hypothesis.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
