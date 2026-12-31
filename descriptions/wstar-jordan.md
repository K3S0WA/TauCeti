WAITING FOR: claude/predual-star on main (which waits for #76631 and #74043). Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: Jordan decomposition in the predual of a W⋆-algebra

Roadmap: VonNeumannAlgebras

This PR decomposes the functionals in the predual of an abstract W⋆-algebra into positive ones. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.PositivePredual — positive spanning and the self-adjoint base norm": "For every complex W*-algebra M, with no trace, separability or sigma-finiteness hypothesis, prove that every self-adjoint member of M_* is a difference of positive members of M_*, and every member of M_* is a complex linear combination of four positive normal functionals", with the "exact norm formula" `‖φ‖ = inf {a(1)+b(1) : a,b∈M_*^+, φ=a−b}`.

- `Submodule.IsPredual.exists_positive_sub_eq_of_norm_lt`: a Hermitian `φ` in a predual `P` with `‖φ‖ < r` is `a - b` for positive functionals `a` and `b` in `P` with `‖a‖ + ‖b‖ < r`.
- `Submodule.IsPredual.isGLB_norm_add_norm`: `‖φ‖` is the infimum of `‖a‖ + ‖b‖`. As `‖a‖ = a 1` for positive `a` (`PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one`), this is the formula of the roadmap.
- `Submodule.IsPredual.exists_four_positive`: every functional in `P` is `a - b + i (c - d)` for positive functionals in `P`.

The roadmap takes a faithful representation and the positive parts of a trace-class operator. The proof here uses neither: positivity in the algebra is detected by the positive functionals in `P`, so the Hahn–Banach theorem shows that the differences `a - b` with `‖a‖ + ‖b‖ ≤ r` are dense in the Hermitian functionals of norm at most `r`, and a series of successive errors makes the approximation exact.

Not here: the decomposition with `‖a‖ + ‖b‖ = ‖φ‖` (Peterson, Theorem 4.3.3), which main has for the whole dual (`ContinuousLinearMap.exists_sub_positiveContinuousLinearMap_of_map_star`) and whose terms are not shown to be in the predual; and the equivalence with complete additivity.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual. Searched also for `Jordan` and for open mapping theorems on cones; `controlled_sum_of_mem_closure` is about subgroups, not about cones.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". On main the decomposition is there for the whole dual only, see above. A branch of ours that is not open yet (`claude/predual-jordan`) proves the statements for concrete von Neumann algebras by vector functionals; with this PR it follows from `VonNeumannAlgebra.isPredual_predual` and is not needed.
- Q3 Hypotheses: declined — `0 < r` in the private `mem_closure_differences` (true for `r = 0` too) and `0 < ε` in the private `exists_norm_sub_sub_le`, used by the proofs. The others are kept with counterexamples. `P.IsPredual`: for `A = ℂ²` and `P` spanned by `δ₀ - δ₁`, the only positive functional in `P` is `0`. `φ ∈ P`: a functional that is not in `P` is no combination of elements of `P`. `φ` Hermitian: `i • 1` on `ℂ`. `‖φ‖ < r`: `φ = 1` on `ℂ` with `r = 1`. In the private `norm_le_of_forall_positive`: `h = i` for self-adjointness, the zero algebra for `0 ≤ u`. In the private `abs_re_le`, `0 < r`: for `r = 0` the set of differences is `0` and bounds nothing.
- Q4 Section variables: checked — the linter reports no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest is `exists_positive_sub_eq_of_norm_lt`, 48 lines with its statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
