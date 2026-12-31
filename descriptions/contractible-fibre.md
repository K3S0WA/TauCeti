Title: feat: numerable bundles with contractible fibre are homotopy equivalences

Roadmap: CharacteristicClasses

This PR proves Dold's theorem that a map `p : E → B` with a numerable trivializing cover and contractible fibre is a homotopy equivalence. The base is an arbitrary space. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "Prove Dold's theorem that a numerable bundle with contractible fibre is a homotopy equivalence, including the local contraction/partition construction".

- `exists_lift_eq_of_contractible_fiber`: a lift of `f : X → B` to `E`, given where a continuous function `τ` on `X` is less than 1, can be extended to all of `X` without changing it where `τ ≤ 0`. The space `X` is arbitrary.
- `exists_lift_of_contractible_fiber`, `exists_homotopy_lift_of_contractible_fiber`: every map to `B` lifts, and two lifts of the same map are homotopic through lifts.
- `exists_lift_of_ndrPair_of_contractible_fiber`: for an NDR pair `(X, A)`, a lift given on `A` extends to `X`.
- `exists_homotopyEquiv_of_contractible_fiber`: `p` is a homotopy equivalence, with a section as homotopy inverse.
- `FiberBundle.exists_homotopyEquiv_proj`: over a normal paracompact base, the projection of a fibre bundle with contractible fibre is a homotopy equivalence, with a section as homotopy inverse.

The proof extends a lift step by step along a countable partition of unity: over the points where the next function is positive, the lift is read in a chart and moved along a contraction of the fibre, for a time depending on the ratio of that function to the sum of the earlier ones. An arbitrary partition is first made countable with `gapPartition` and `gapTrivialization` from main. The statement about NDR pairs also uses that `p` is a Hurewicz fibration, and the relative homotopy lifting theorem on main.

Not here: Dold's theorem for maps that are fibre homotopy trivial over a numerable cover but have no trivializations, and his theorem on fibrewise maps. The applications to principal bundles need the classification of these and follow separately.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no numerable bundles and no homotopy equivalence for bundles with contractible fibre.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched for `ContractibleSpace` together with bundles and fibrations, "shrinkable", "contractible fibre" and "Dold". Main has Dold's theorem that such a map is a Hurewicz fibration (`HurewiczFibration/LocallyTrivial.lean`), and weak homotopy equivalences for fibrations, but not this statement. No open PR on it was found.
- Q3 Hypotheses: declined — `[NormalSpace B]` in the statement for paracompact bases is used for the partition of unity; I have no counterexample without it. The other statements assume nothing on the spaces, and the trivializations need only be defined where the functions do not vanish.
- Q4 Section variables: checked — the two private lemmas that do not use contractibility omit it.
- Q5 Proofs of at most 50 lines: checked — the longest are those of the private lemmas `exists_contracted_lift` and `exists_lift_nat`, each under 45 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
