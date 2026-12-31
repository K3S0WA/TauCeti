Title: feat: homotopy invariance of numerable principal bundles

Roadmap: TopologicalKTheory

This PR defines numerable principal bundles and proves that homotopic maps pull back a numerable principal bundle to equivalent bundles, for every topological group and every space. Target: `TauCetiRoadmap/TopologicalKTheory/README.md`, T6.4: "Define numerability", "prove it for bundles over paracompact Hausdorff bases", "its preservation by pullback along every continuous map", and "Prove homotopy invariance for a numerable principal bundle over X×I with X an arbitrary space". `CharacteristicClasses/README.md` §1.1b uses this for the classification by Milnor's join.

- `PrincipalBundle.IsNumerable`: there are a partition of unity on the base, indexed by `ℕ`, and equivariant trivializations defined near the supports of its functions. `IsNumerable.of_partitionOfUnity` shows that any index set will do, and that the trivializations need only be defined where the functions do not vanish.
- Pullbacks, fibre products and equivalent bundles of numerable bundles are numerable, and so is every principal bundle over a normal paracompact base.
- `IsNumerable.isHurewiczFibration_associatedBundle`: the bundles associated with a numerable principal bundle are Hurewicz fibrations.
- `IsNumerable.exists_equiv_pullback_eq`: for numerable `P` and `Q` over `X × [0, 1]`, every equivalence between their restrictions to `X × {0}` extends to an equivalence `P ≃ Q`.
- `IsNumerable.nonempty_equiv_pullback`: pullbacks along homotopic maps are equivalent.
- `IsNumerable.nonempty_globalTrivialization`: over a contractible space a numerable principal bundle is trivial.

The proof is not the one sketched in T6.4, which glues trivializations over `V × [a, b]` and composes lifts along the partial sums of a partition of unity on `X`. Equivalences `P ≃ Q` are the sections of a bundle associated with the principal `(G × G)`-bundle `P ×_B Q`, with fibre `G`. That bundle has a numerable trivializing cover, so Dold's theorem on main (`isHurewiczFibration_of_isSubordinate_trivialization`) makes it a Hurewicz fibration, and a section over `X × {0}` extends. Dold's theorem thus replaces the partition argument of the roadmap. The result is slightly stronger than asked, since it extends a given equivalence. As in the roadmap, there is no hypothesis on `X`, and neither a classifying space nor a connection is used.

Additions to existing files: a section of a principal bundle over an open set trivializes the associated bundles there (`AssociatedBundle.trivializationOfSection`; the existing `prodHomeomorphOfSection` is now its case of a global section); pullbacks and products of partitions of unity; pullback of principal bundles along the identity, along composites and along equal maps; a section over `A × {0}` of a map to `A × I` with the homotopy lifting property extends.

Not here: classifying maps, the remaining items of T6.4, and the vector bundle and circle bundle cases already on main, which have their own proofs over paracompact bases.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no numerable bundles, and no pullback or product of a `PartitionOfUnity`.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — `prodHomeomorphOfSection` was generalized instead of adding a second construction next to it. A global trivialization is the existing `PrincipalBundle.GlobalTrivialization`. The passage to a countable partition is `gapPartition` and `gapTrivialization` from main. Homotopy invariance on main covers `U(1)`-bundles and vector bundles over paracompact bases only; no open PR on it was found.
- Q3 Hypotheses: declined in part; changed — `IsNumerable.pullback` no longer assumes nonempty fibres, which follow from numerability (`IsNumerable.nonempty_fiber`). `IsNumerable` and its closure properties are stated for families with right actions and topologized total space, without `PrincipalBundle`, except where the proof uses its trivializations. Partitions of unity may have any index set. Not done: `[IsTopologicalGroup G]` in the homotopy invariance, used for the continuity of the action on `G` whose associated bundle has the equivalences as sections, and `[NormalSpace B]` for paracompact `B`, used for the subordinate partition of unity; I have neither a proof without them nor a counterexample.
- Q4 Section variables: changed — the part on fibrations has its own section, so that it does not assume that the fibres form a principal bundle.
- Q5 Proofs of at most 50 lines: checked — all are under 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
