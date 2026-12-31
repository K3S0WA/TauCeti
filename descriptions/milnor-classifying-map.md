Title: feat: the classifying map of a numerated principal bundle

Roadmap: CharacteristicClasses

This PR constructs the classifying map of a principal bundle with a countable numeration to Milnor's classifying space, and the isomorphism with the pulled-back universal bundle. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "Apply the supplied countable partition to the chosen principal-bundle trivializations to construct this stage's equivariant join map and prove its pullback isomorphism and classifier naturality". The topological group and the base are arbitrary.

- `MilnorTotalSpace.ofCoord`: continuous nonnegative functions `w i`, `i : ℕ`, finitely many nonzero at each point and with sum 1, and labels continuous where `w i` is positive, define a continuous map to Milnor's join, equivariant if the coordinates are. The functions need not be locally finite. The existing `ofFinCoord`, for finitely many functions, is now defined through it, with the same lemmas.
- `PrincipalBundle.classifyingMap`: an equivariant map `F : P → EG` covers a unique map `f : B → BG`.
- `PrincipalBundle.equivPullbackClassifyingMap`: `P` is equivalent to `f^*EG`, by `p ↦ (p.proj, F p)`. Conversely, an equivalence `P ≃ f^*EG` gives an equivariant map with classifying map `f` (`Equiv.toMilnorTotalSpace`, `Equiv.classifyingMap_toMilnorTotalSpace`).
- `PrincipalBundle.milnorMap`: a partition of unity `ρ` on `B` indexed by `ℕ`, with equivariant trivializations defined where its functions do not vanish, gives the equivariant map with weights `ρ n` and with the chart coordinates as labels. Hence `P` is a pullback of `EG` (`exists_equiv_pullback_milnorBundleFiber`).
- Naturality in the base (`classifyingMap_comp_lift`), and in the group: if `P ≃ f^*EG`, then the extension of `P` along a continuous homomorphism `φ : G → H` is equivalent to `(Bφ ∘ f)^*EH` (`Equiv.extendPullback`).

The closed pull request #61168 by Vilin97 contained a map `milnorMap` built in the same way, from the weights of a partition and labels read in charts, together with the pullback equivalence. The construction is Milnor's; the code here was written independently, and is stated through `PrincipalBundle.Equiv.ofEquivariant` from main.

Not here: numerations with an arbitrary index set, which main reduces to countable ones by `PartitionOfUnity.gapPartition`; uniqueness of the classifying map up to homotopy; the extension of equivariant maps over CW pairs. The classifying map of the finite torus models on main (`ComplexProjectiveSpace.torusModelClassifyingMap`) is defined on an orbit space, not on the base of a bundle, and is left as it is.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has neither Milnor's join nor principal bundles.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — `ofFinCoord` is derived from the new `ofCoord`, which removes its own continuity proof. The equivalence uses `Equiv.ofEquivariant`, the extension `Extend.principalEquivOfEquivariant`. No open PR on classifying maps to `MilnorClassifyingSpace` was found, except #76292 on their uniqueness.
- Q3 Hypotheses: declined in part — the partition of unity is not assumed subordinate: the charts need only contain the points where the function does not vanish, not its closed support. `[IsTopologicalGroup G]` is assumed only for the equivalences of bundles, by `Equiv.ofEquivariant`. Not done: whether it can be weakened there; I have neither a proof nor a counterexample. `[∀ b, Nonempty (P b)]` in `classifyingMap_comp_lift` follows from the other hypotheses, but the statement needs it as an instance for the bundle structure of the pullback.
- Q4 Section variables: checked — variables a statement does not need are omitted.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
