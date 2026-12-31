WAITING FOR: claude/predual-order (#76631) and claude/dixmier-ng (#74043) on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: the star and positivity in a C⋆-algebra with a predual

Roadmap: VonNeumannAlgebras

This PR proves that the star of a W⋆-algebra is weak-⋆ continuous and that the positive functionals in the predual detect positivity, without representing the algebra on a Hilbert space. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction", which asks to "own the W*-algebra specialization: weak-star closedness of the positive cone, separate weak-star continuity of multiplication before representation, predual uniqueness and a faithful ultraweakly continuous concrete representation". These two facts are what the last three items use; "state separation for Sakai's theorem" is among the needs listed there. It continues #76631.

- `Submodule.IsPredual.ofConv_star_mem`: a predual is stable under `φ ↦ star ∘ φ ∘ star`. So the star preserves weak-⋆ limits, with no bound on the net (`Submodule.IsPredual.tendsto_star`).
- `Submodule.IsPredual.nonneg_iff_forall_positive`: `0 ≤ a` if and only if `0 ≤ ω a` for all positive functionals `ω` in the predual.
- `Submodule.IsPredual.eq_of_forall_positive_apply_eq`: these functionals separate points.

The mechanism: the positive cone is weak-⋆ closed (#76631). A self-adjoint contraction `a` satisfies `0 ≤ a + 1`, so bounded weak-⋆ limits of self-adjoint elements are self-adjoint, which gives continuity of the star on the unit ball; by the criterion `Submodule.mem_iff_forall_tendsto_zero` of #74043 this is enough. The Hahn–Banach theorem for the cone in the weak-⋆ topology gives functionals in the predual with nonnegative real part on the cone, and the average with the image under the star is positive.

The weak-⋆ continuity of the star was proved in Lean before, in Jireh Loreaux's project LeanOA (https://github.com/j-loreaux/LeanOA, `LeanOA/Ultraweak/ContinuousStar.lean`). No code of it was used.

Not here: multiplication, uniqueness of the predual, representations.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". Main has that states detect positivity, for all states; here only those in the predual are used.
- Q3 Hypotheses: declined — the bound `‖v i‖ ≤ 1` in the private `isSelfAdjoint_of_tendsto` and the self-adjointness of `a` in the private `exists_positive_not_nonneg` follow in the end from the theorems, but the proofs come before them. The others are kept with counterexamples. `P.IsPredual`: for `A = ℂ²` and `P` spanned by `φ = (1, i)`, the functional `star ∘ φ ∘ star = (1, -i)` is not in `P`, and the constant net `(1, i)` tends to `0` on `P` while its star does not; for `P = 0` every element would be nonnegative. `φ ∈ P`: a Banach limit on `ℓ^∞` is Hermitian, not in `ℓ¹`, and vanishes on the truncations of `1`. `[l.NeBot]`: along `⊥` everything is a limit. `CompleteSpace E` in the private Hahn–Banach lemma: the dense subspace of `ℓ¹` of finitely supported `φ` with `∑ (n + 1) φ n = 0` has no nonzero nonnegative element, so nothing separates `-1` from the cone. The order and `StarOrderedRing` are needed to state the second part.
- Q4 Section variables: checked — the order is introduced only for the second part; the linter reports no unused variables.
- Q5 Proofs of at most 50 lines: checked — the longest is `tendsto_star_zero`, about 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
