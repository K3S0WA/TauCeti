WAITING FOR: claude/principal-classification on main. The branch contains it. Delete this line and rebase before opening.
Title: feat: Milnor's classifying space of a product of groups

Roadmap: CharacteristicClasses

This PR proves that the map `B(G × H) → BG × BH` induced by the two projections is a homotopy equivalence, for all topological groups `G` and `H`, with `B` Milnor's classifying space. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "Prove functoriality under continuous homomorphisms, products and subgroup-associated fibrations"; this is the part on products.

- `PrincipalBundle.FiberProd.extendFstEquiv` and `equivFiberProdExtend`: extending `P ×_B Q` along the first projection gives back `P`, and every principal `(G × H)`-bundle is the fibre product of its two extensions.
- `NumerablePrincipalBundle.prodClassEquiv`: isomorphism classes of numerable principal `(G × H)`-bundles over `X` are pairs of isomorphism classes, naturally in `X`.
- `MilnorClassifyingSpace.prodHomotopyEquiv`: the homotopy equivalence `B(G × H) ≃ BG × BH`.

The homotopy inverse is a map classifying the fibre product of the two universal bundles over `BG × BH`; that the composites are homotopic to the identity follows from the classification of numerable principal bundles. No compactly generated topology or hypothesis on `G` and `H` is needed.

Not here: the subgroup-associated fibrations of the same roadmap item.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no classifying spaces of topological groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the fibre product, its congruence and `extendSndEquiv`, which are used; it has no `extendFstEquiv` and no statement on products for `MilnorClassifyingSpace`. No open PR on it was found.
- Q3 Hypotheses: declined — `[IsTopologicalGroup G]` and `[IsTopologicalGroup H]` are inherited from the extension of the structure group and the classification; I have neither a proof without them nor a counterexample. The product of classes and the map `B(G × H) → BG × BH` do not assume them.
- Q4 Section variables: checked — the two hypotheses enter after the statements that do not need them.
- Q5 Proofs of at most 50 lines: checked — all are under 25 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
