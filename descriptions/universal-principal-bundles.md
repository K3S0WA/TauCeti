WAITING FOR: claude/principal-classification, claude/contractible-fibre and claude/equivariant-extension-cw, all on main. The branch contains all three. Delete this line and rebase before opening.
Title: feat: numerable principal bundles with contractible total space are universal

Roadmap: CharacteristicClasses

This PR proves that a numerable principal `G`-bundle with contractible total space classifies numerable principal `G`-bundles, and that its base is homotopy equivalent to Milnor's classifying space `BG`, for every topological group `G`. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "classification of numerable principal G-bundles by [X,B_join(G)]" and the comparisons of `BG` with other models "by the actual universal-bundle maps", for which this gives a criterion.

- `PrincipalBundle.IsNumerable.exists_equivariantMap`, `homotopicWith_of_equivariant`: a contractible space `Z` with a continuous right action of `G` receives an equivariant map from every numerable principal `G`-bundle, and any two are homotopic through equivariant maps.
- `PrincipalBundle.IsNumerable.exists_equivariantMap_eqOn`: for an NDR pair `(B, A)`, an equivariant map to `Z` given over `A` extends over `B`.
- `PrincipalBundle.IsNumerable.exists_homotopyEquiv_of_contractibleSpace`: the bases of two numerable principal `G`-bundles with contractible total spaces are homotopy equivalent, by a map covered by an equivariant map.
- `PrincipalBundle.IsNumerable.exists_homotopyEquiv_milnorClassifyingSpace`: the base of a numerable principal bundle `P` with contractible total space is homotopy equivalent to `BG`, by a map that pulls back `EG` to `P`.
- `NumerablePrincipalBundle.pullbackClass_toClass_eq_iff`, `exists_pullbackClass_toClass_eq`: maps to that base are homotopic exactly when the pullbacks are isomorphic, and every numerable principal bundle is a pullback.

Equivariant maps `Q → Z` are the sections of the associated bundle `Q ×_G Z`. This is a numerable bundle with contractible fibre, so sections exist, extend and are unique up to homotopy by Dold's theorem.

Not here: the converse, that a universal bundle has contractible total space; the recognition theorem for CW complexes and weakly contractible total spaces, which §1.1b asks for separately; and the comparison with particular models such as Grassmannians.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no principal bundles or classifying spaces of topological groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched for `ContractibleSpace` with principal bundles and for equivariant maps to contractible spaces. For `Z = EG` the uniqueness is also `MilnorTotalSpace.homotopicWith_of_equivariant` of #76292, which needs no numerability and no principal bundle, so neither statement contains the other. No open PR on universal bundles was found.
- Q3 Hypotheses: declined — `[IsTopologicalGroup G]` in the comparison and the classification is inherited from the pullback equivalences; I have neither a proof without it nor a counterexample. The statements on equivariant maps need only `[ContinuousInv G]`.
- Q4 Section variables: checked — unused ones are omitted in the private lemmas.
- Q5 Proofs of at most 50 lines: checked — all are under 45 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
