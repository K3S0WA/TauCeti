WAITING FOR: claude/sakai (which waits for claude/predual-mul, claude/predual-star, #76631, #76632 and #74043) on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: W⋆-algebras with separable predual

Roadmap: VonNeumannAlgebras

This PR proves that a W⋆-algebra has separable predual if and only if it has a faithful normal representation on a separable Hilbert space. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "an algebra has separable predual exactly when it has a faithful normal representation on a separable Hilbert space (the equivalence recalled in Hiai, §1.8, p. 9, and Peterson, §2.8, p. 36; Anantharaman–Popa, Definition 2.6.6, p. 48, call such algebras separable)".

- `Submodule.IsPredual.separableSpace_iff_exists_representation`: the equivalence, for a unital C⋆-algebra with a given predual. Normal is `Submodule.IsNormalRepresentation`: the matrix coefficients are in the predual.
- `Submodule.IsPredual.exists_positive_mem_forall_eq_zero`: a separable predual contains a positive functional that vanishes at no nonzero nonnegative element.

The roadmap cuts down a representation to a separable invariant subspace. Here the representation is the GNS representation of the faithful functional, a weighted sum over a dense sequence of the positive functionals in the predual; its Hilbert space is separable since countably many elements of the algebra separate the predual. For the converse, the predual is the closed span of the matrix coefficients (`Submodule.IsPredual.eq_topologicalClosure_span`).

Not here: countable decomposability, and the metrizability of the unit ball.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". Main has `PositiveContinuousLinearMap.exists_faithful_positiveContinuousLinearMap` for norm separable C⋆-algebras, with no predual; its lemmas on series of positive functionals are used here. A norming countable set is `IsSeparable.exists_countable_norming` from main. A branch of ours that is not open yet (`claude/predual-separable`) concerns separable invariant subspaces of concrete algebras.
- Q3 Hypotheses: declined — that the coefficients are in `P` is part of the property that the equivalence is about; for it there is no counterexample here. The others are kept with counterexamples. `SeparableSpace P`: `ℓ^∞(ℝ)`, where every functional in `ℓ¹(ℝ)` has countable support; for the GNS spaces, a vector functional on the bounded operators of a nonseparable Hilbert space. `P.IsPredual`: `P = 0`, `A = ℂ`. `ω ∈ P` in the private `separableSpace_gns`: `ℓ^∞` has separable predual, and also states whose GNS space is not separable, since `βℕ` maps onto `{0, 1}^ℝ` and carries a measure that lifts the product measure. Injectivity, in the converse: `ℓ^∞(ℝ)` represented on `ℂ` by a coordinate.
- Q4 Section variables: checked — the linter reports no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest is `exists_positive_mem_forall_eq_zero`, about 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
