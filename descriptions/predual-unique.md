WAITING FOR: claude/predual-mul (which waits for claude/predual-star, #76631, #76632 and #74043) on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: the predual of a W⋆-algebra is unique

Roadmap: VonNeumannAlgebras

This PR proves that a C⋆-algebra has at most one predual, as a subspace of its dual. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "predual uniqueness" for the W*-algebra specialization, and "Prove intrinsic uniqueness of the von Neumann predual". It also proves, for abstract W⋆-algebras, the first equivalence of "V4.PositivePredual": "For every already given bounded positive functional φ, prove equivalence of ultraweak continuity, preservation of bounded increasing positive nets".

- `Submodule.IsPredual.mem_iff_upperScottContinuous`: a positive functional is in a predual if and only if it is normal, that is, preserves least upper bounds of directed sets (Mathlib's `UpperScottContinuous`).
- `Submodule.IsPredual.unique`: two preduals are equal.
- `WStarAlgebra.predual`, with `WStarAlgebra.isPredual_iff`.
- `Submodule.IsPredual.comp_linearIsometryEquiv_mem_iff`: linear isometric isomorphisms preserve the predual; `Submodule.IsPredual.tendsto_starAlgEquiv_iff`: star isomorphisms are homeomorphisms for the weak-⋆ topologies.

The proof of normal ⇒ predual compares a normal `ω` with a positive functional `ψ` in the predual below some nonzero `t`, by Zorn's lemma. This and the maximal element below are the steps of Sakai (§1.13); he uses projections and maximal abelian subalgebras, and here positive elements and their square roots replace them. The GNS space of `ψ` and the Riesz theorem then show that `x ↦ ω (x * t)` is in the predual. A maximal positive contraction with this property is `1`. For uniqueness, two preduals share their positive functionals; these separate points and the unit ball is compact, so the two topologies agree on it. No decomposition of functionals into positive ones is used.

The Lean project LeanOA has a public blueprint, *WStarAlgebras have Unique Preduals* (https://j-loreaux.github.io/LeanOA/blueprint/), for Sakai's proof of the same theorem. No code or text of it was used; whether its Lean proof is complete was not checked. The file names it.

Not here: complete additivity, and the four positive functionals, which are a pull request of their own.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual. `UpperScottContinuous` is Mathlib's; there is no result on it for functionals on C⋆-algebras.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". #75137 (open) proves local domination of a normal functional by a vector functional for von Neumann algebras on a Hilbert space; the private `exists_forall_re_le` is an analogue for two functionals on an abstract W⋆-algebra, where there are no vectors, and with positive elements in place of projections.
- Q3 Hypotheses: declined — `[WStarAlgebra A]` in the private `exists_forall_re_le`, used for the suprema in Zorn's lemma; `s ⊆ Icc 0 1` and `s.Nonempty` in the private `comp_mul_flip_mem_of_isLUB`. The others are kept with counterexamples. `P.IsPredual`: with `P` spanned by a Banach limit on `ℓ^∞`, a positive functional in `P` is not normal; for `unique`, `0` and the dual of `ℂ`. In `comp_linearIsometryEquiv_mem_iff`: `A = V = ℂ²`, `e` the swap, one of the subspaces spanned by `δ₀` and the other the whole dual; in `tendsto_starAlgEquiv_iff`, one of the subspaces `0`. Normality in the private lemmas: a Banach limit and the truncations of `1`. `0 ≤ t` and `k ≠ 0` in the private lemmas: the square root, and the conclusion `t ≠ 0`.
- Q4 Section variables: checked — the order is a variable only in the section that uses it; the linter reports no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest is `comp_mul_flip_mem_of_forall_re_le`, about 33 lines; it was split off a longer one.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
