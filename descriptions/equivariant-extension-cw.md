Title: feat: equivariant maps out of principal bundles over relative CW complexes

Roadmap: CharacteristicClasses

This PR extends equivariant maps from a principal `G`-bundle over a relative CW complex `(X, A)` to a right `G`-space `Z`, for every topological group `G`. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "Prove global continuity by assembling a section of P×_G EG over X, with left action g·v=v·g⁻¹; the CW weak topology applies to the section on the base" and "Recover F from principal charts, rather than assuming products with arbitrary G preserve a CW final topology".

- `exists_lift_skeletonLT_of_forall_closedBall`, `exists_lift_of_forall_closedBall`: let `p : E → B` be a map such that lifts from the sphere of a map from the closed ball to `B` extend over the ball, in the dimensions of the cells of a relative CW complex `C`. Then a lift on a skeleton, or on the base, of a map `C → B` extends to `C`.
- `AssociatedBundle.exists_section_of_equivariantOn`, `AssociatedBundle.exists_equivariantMap_of_section`: equivariant maps from `Q` to `Z` as sections of `Q ×_G Z`, in one direction for maps given only over a subset of the base.
- `PrincipalBundle.exists_equivariantMap_eqOn_of_relCWComplex`: if every map from the boundary sphere of a cell of `(X, A)` to `Z` is null-homotopic, an equivariant map to `Z` given over `A` extends over `X`.
- `PrincipalBundle.exists_equivariantMap_of_cwComplex`: a contractible `Z` receives an equivariant map from every principal `G`-bundle over a CW complex.

The existing extension lemma for maps out of a relative CW complex (`exists_extension_skeletonLT_of_nullhomotopic`) is now deduced from the lifting theorem, as the case of a map to a point. This removes its own induction over skeleta. Its statement and those of its corollaries are unchanged.

Over a cell the roadmap uses that the pulled-back bundle is trivial, by homotopy invariance. Here the characteristic map is lifted to `Q` instead, by the homotopy lifting property of fibre bundles for cubes, which is on main; so homotopy invariance of principal bundles is not needed.

Not here: the application to Milnor's join and the classification over CW complexes, which follow separately; the converse of the recognition theorem.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no lifting or extension theorems for its classical CW complexes and no principal bundles.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — main had the extension lemma, now a corollary, and relative lifting of homotopies for Serre fibrations (`SerreFibration/CWComplex.lean`), which prescribes a lift at time 0 and so does not give the lifts constructed here. `AssociatedBundle.continuousSectionEquiv` on main covers maps to a left `G`-space on the whole total space. No open PR on equivariant extension over CW complexes was found.
- Q3 Hypotheses: declined — `[T2Space X]` is the hypothesis of the gluing lemmas for skeleta on main; I did not try to remove it. `G` need only have a continuous inversion, and the lifting theorem does not assume that `p` is continuous or a fibration.
- Q4 Section variables: checked — unused ones are omitted.
- Q5 Proofs of at most 50 lines: checked — all are under 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
