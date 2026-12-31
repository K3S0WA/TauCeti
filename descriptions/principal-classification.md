WAITING FOR: claude/numerable-principal-classes and claude/milnor-equivariant-homotopy (#76292), both on main. The branch contains both. Delete this line and rebase before opening.
Title: feat: the classification of numerable principal bundles

Roadmap: CharacteristicClasses

This PR completes the classification of numerable principal `G`-bundles over a space `X` by homotopy classes of maps `X → BG`, for every topological group `G` and every space `X`, with `BG` Milnor's classifying space. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "classification of numerable principal G-bundles by [X,B_join(G)]" and "independence of partitions".

- `PrincipalBundle.classifyingMap_homotopic`: the classifying maps of any two equivariant maps `P → EG` are homotopic, so the homotopy class does not depend on the numeration.
- `PrincipalBundle.homotopic_iff_nonempty_equiv`: `f` and `g` are homotopic if and only if `f^*EG` and `g^*EG` are equivalent.
- `NumerablePrincipalBundle.homotopyClassEquiv`: the bijection from `[X, BG]` to the isomorphism classes. Its naturality in `X` and in `G` is proved with the map itself, in `IsoClass.lean`.
- `NumerablePrincipalBundle.exists_extendClass_eq_iff`: the structure group of the bundle classified by `f : X → BH` reduces along a continuous homomorphism `φ : G → H` if and only if `f` lifts along `Bφ` up to homotopy.

Not here: the bijection for all principal bundles over CW complexes by extension over cells, which §1.1b also asks for and which follows separately, and the comparison with Grassmannians.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no classifying spaces of topological groups in this sense.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the classification of vector bundles by Grassmannians (`Topology/Grassmannian/Infinite/Classification.lean`), not of principal bundles; no open PR on it was found.
- Q3 Hypotheses: declined in part — uniqueness of the classifying map needs no hypothesis on the group or on the base; `[IsTopologicalGroup G]` enters with homotopy invariance. Not done: whether it can be weakened there; I have neither a proof nor a counterexample.
- Q4 Section variables: checked — the uniqueness statements have their own section.
- Q5 Proofs of at most 50 lines: checked — all are under 15 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
