WAITING FOR: claude/predual-mul (which waits for claude/predual-star, #76631, #76632 and #74043) on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: Sakai's theorem on W⋆-algebras

Roadmap: VonNeumannAlgebras

This PR proves that a C⋆-algebra with a predual is isomorphic to a von Neumann algebra on a Hilbert space. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "every C*-algebra with `WStarAlgebra` is star-isomorphic to a concrete von Neumann algebra, through the direct sum of the GNS representations of the states lying in the predual (Sakai's theorem: Peterson, Theorem 4.4.6, p. 66): this is `exists_vonNeumannAlgebra_starAlgEquiv`", and "a faithful ultraweakly continuous concrete representation inducing the given predual".

- `WStarAlgebra.exists_vonNeumannAlgebra_starAlgEquiv`: Sakai's theorem.
- `Submodule.IsPredual.exists_injective_normal_representation`: a faithful unital representation that is normal with respect to the given predual (`Submodule.IsNormalRepresentation`): all its matrix coefficients are in the predual.
- `Submodule.IsPredual.centralizer_centralizer_range`: the image of any such representation is equal to its double commutant.
- `Submodule.IsPredual.eq_topologicalClosure_span`: any such representation determines the predual, as the closed span of its matrix coefficients.

The representation is the direct sum over all positive functionals in the predual, which avoids normalizing them and covers the zero algebra. It is faithful since these functionals separate points, and normal by separate continuity of multiplication. Its image is a von Neumann algebra by Tau Ceti's criterion `StarSubalgebra.double_commutant_iff_isCompact_image_ofCLM_inter_closedBall`: the unit ball of the image is the image of the unit ball, which is weak-⋆ compact.

Not here: uniqueness of the predual, which is a pull request of its own and is not used, and the converse, that a von Neumann algebra has a predual.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". Direct sums of representations, their nondegeneracy and injectivity, and the compactness criterion are taken from main.
- Q3 Hypotheses: declined — injectivity in `centralizer_centralizer_range`: the image of a normal representation that is not faithful is a von Neumann algebra too, which needs the theory of weak-⋆ closed ideals. The others are kept with counterexamples. `P.IsPredual`: `C([0, 1])` on `L²([0, 1])` with `P` the whole dual: the image is not a von Neumann algebra, and the closed span of the matrix coefficients is `L¹`, not `P`; for the existence, `P = 0`. Coefficients in `P`: the universal representation of `ℓ^∞`, whose double commutant is the bidual and whose coefficients span the whole dual. Injectivity in `eq_topologicalClosure_span`: the first coordinate of `ℂ²`. `[WStarAlgebra A]`: `C([0, 1])`.
- Q4 Section variables: checked — the linter reports no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest is `exists_injective_normal_representation`, about 33 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
