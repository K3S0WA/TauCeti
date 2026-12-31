WAITING FOR: claude/principal-homotopy-invariance and claude/milnor-classifying-map, both on main. The branch contains both. Delete this line and rebase before opening.
Title: feat: isomorphism classes of numerable principal bundles

Roadmap: CharacteristicClasses

This PR defines the isomorphism classes of numerable principal `G`-bundles over a space `X` and the map from `[X, BG]` to them, and proves that this map is well defined, surjective and natural in `X` and in `G`. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "classification of numerable principal G-bundles by [X,B_join(G)]" and "functoriality under continuous homomorphisms". The space and the topological group are arbitrary.

- `IsNumerable.exists_equiv_pullback`: every numerable principal `G`-bundle is a pullback of Milnor's bundle `EG → BG`, and `EG` is numerable (`isNumerable_milnorBundleFiber`).
- `NumerablePrincipalBundle G X` and `NumerablePrincipalBundle.IsoClass G X`: numerable principal bundles and their isomorphism classes, with pullback, which depends only on the homotopy class of the map and is a bijection for a homotopy equivalence (`pullbackClassEquiv`).
- `NumerablePrincipalBundle.ofHomotopyClass`: the map `[f] ↦ [f^*EG]`; it is surjective.
- Extension of the structure group along a continuous homomorphism `φ : G → H` preserves numerability (`IsNumerable.extend`), and on classes corresponds to composition with `Bφ`. It is functorial in `φ` and commutes with pullback.

The fibres of a `NumerablePrincipalBundle G X` lie in the universe of `G`. By the first result this loses no isomorphism class.

Not here: injectivity, which needs that equivariant maps to `EG` are unique up to homotopy (#76292).

The definitions `pullback`, `milnor` and `extend` are exposed, because equivalences are stated for the fibres of the bundles they define. Maps out of `IsoClass` are defined with `IsoClass.lift`.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no principal bundles. It has no name for the set of free homotopy classes, so the quotient by `ContinuousMap.Homotopic` is written out.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has isomorphism classes of vector bundles (`FiniteRankBundleCore.RankClass`) but no type of principal bundles or of their classes, and no open PR on them was found.
- Q3 Hypotheses: declined in part — the type, its classes and their pullback need no hypothesis on `G`; `[IsTopologicalGroup G]` enters with homotopy invariance. Not done: whether it can be weakened there; I have neither a proof nor a counterexample.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 15 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
