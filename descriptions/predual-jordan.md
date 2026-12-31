WAITING FOR: claude/von-neumann-predual on main (which waits for claude/trace-class-duality, claude/predual-weak-star-closed and claude/ultraweak-weak-star). Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: positive functionals in the predual of a von Neumann algebra

Roadmap: VonNeumannAlgebras

This PR decomposes functionals in the predual of a von Neumann algebra on a Hilbert space into positive ones. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.PositivePredual — positive spanning and the self-adjoint base norm": "every self-adjoint member of M_* is a difference of positive members of M_*, and every member of M_* is a complex linear combination of four positive normal functionals", with the norm formula `‖φ‖ = inf {a(1)+b(1) : a,b∈M_*^+, φ=a−b}`. The roadmap states this for every complex W⋆-algebra; here it is proved for concrete ones.

- `VonNeumannAlgebra.isGLB_map_one_add_map_one`: for a selfadjoint `φ` in the predual, `‖φ‖` is the infimum of `a 1 + b 1` over the decompositions `φ = a - b` into positive functionals in the predual.
- `VonNeumannAlgebra.exists_nonneg_sub_eq_of_norm_lt`: for each `r > ‖φ‖` there is such a decomposition with `a 1 + b 1 < r`.
- `VonNeumannAlgebra.exists_nonneg_sub_add_I_smul_sub`: every functional in the predual is `a - b + i (c - d)` for positive functionals `a, b, c, d` in the predual.

The roadmap suggests to split a Hermitian trace-class operator into its positive and negative parts. The proof here needs no spectral theory. It writes `φ x = ∑ₖ ⟪ηₖ, x ξₖ⟫` with `‖ξ‖²` and `‖η‖²` below `r`. If `φ` is selfadjoint, then by polarization it is the difference of the vector functionals of `(ξ + η) / 2` and `(ξ - η) / 2`, and by the parallelogram law their values at `1` add up to `(‖ξ‖² + ‖η‖²) / 2`.

Not here: that the infimum is attained, abstract W⋆-algebras, and the characterization of positive functionals in the predual by normality.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked for "Jordan decomposition" and for positive functionals on C⋆-algebras. Mathlib has the Jordan decomposition of signed measures, and `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`, which is used.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — I looked for "Jordan decomposition", "four positive" and "normal functional", on main and in the titles and texts of open PRs. No decomposition of functionals on operator algebras was found. #75137 is about domination of a positive normal functional by a vector functional on a corner.
- Q3 Hypotheses: checked — kept with counterexamples: membership of `φ` in the predual (positive functionals in the predual span a subspace of it, so a functional outside it has no decomposition); selfadjointness (`M = ℂ` and `φ = i`; a difference of positive functionals is selfadjoint); `‖φ‖ < r` (since `‖φ‖ ≤ a 1 + b 1` for every decomposition). Completeness of `H` is needed to state the results.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 35 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
