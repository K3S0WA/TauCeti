WAITING FOR: claude/trace-class-duality, claude/predual-weak-star-closed and claude/ultraweak-weak-star, all on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: the predual of a von Neumann algebra

Roadmap: VonNeumannAlgebras

This PR shows that a von Neumann algebra on a Hilbert space is the dual of the Banach space of its ultraweakly continuous linear functionals, hence a W⋆-algebra in Mathlib's sense. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "Denote the ultraweakly continuous linear functionals by M_* and identify them isometrically with this quotient" and "A concrete von Neumann algebra has a Banach predual in the sense of `WStarAlgebra`, the conjugate Banach space of M_*". The latter is `exists_predual` in `Suggested.lean`.

For a subspace `V` of the bounded operators `F → E` between Hilbert spaces over `ℝ` or `ℂ`:

- `Submodule.ultraweakDual`: the ultraweakly continuous linear functionals on `V`, as a subspace of the Banach dual. They are the functionals `X ↦ Tr (X T)` for trace-class `T` (`mem_ultraweakDual_iff_exists_trace_comp_eq`), and pointwise convergence on them is the ultraweak topology of `V` (`isInducing_evalOn_ultraweakDual`). They form a separable space if `E` and `F` are separable.
- `Submodule.isPredual_ultraweakDual`: if `V` is ultraweakly closed, they form a predual of `V`.
- `Submodule.quotientKerTracePairingEquiv`: this predual is isometrically the quotient of the trace class by the `T` with `Tr (X T) = 0` for all `X ∈ V`. So a functional is represented by trace-class operators of trace norm arbitrarily close to its norm (`exists_trace_comp_eq_of_norm_lt`).

For a von Neumann algebra `M` on `H`:

- `VonNeumannAlgebra.predual`, the range of `VonNeumannAlgebra.tracePairing`, with `isPredual_predual`, two membership criteria, and separability for separable `H`. Its elements are normal in the sense of main's `VonNeumannAlgebra.IsNormalFunctional` (`isNormalFunctional_of_mem_predual`).
- An instance `WStarAlgebra M.toStarSubalgebra`. Mathlib asks for a conjugate-linear identification of `M` with a dual space. It is the linear identification with the dual of `M.predual`, composed with the star; this is the same as taking the conjugate Banach space of `M.predual`.
- `wStarAlgebra_iff_exists_isPredual`: a C⋆-algebra is a `WStarAlgebra` exactly when some subspace of its dual is a predual in the sense of `Submodule.IsPredual`.

Not here: that every bounded normal functional is in the predual; uniqueness of the predual; that every abstract W⋆-algebra is isomorphic to a von Neumann algebra on a Hilbert space; and the converse of the statement on separability.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked for instances and uses of `WStarAlgebra` and for ultraweakly continuous functionals; Mathlib has the definition of `WStarAlgebra` only.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — I looked for "predual", "ultraweak", "WStarAlgebra" and "normal functional". Main has `VonNeumannAlgebra.isClosed_image_ultraweakOfCLM`, which is used, `isNormalFunctional_of_continuousOn`, which gives normality of the elements of the predual, and `WStarAlgebra.exists_isPredual`, of which the converse is added. Open PR #75137 treats domination of normal functionals and has no predual.
- Q3 Hypotheses: checked — completeness of the Hilbert spaces is needed to state the results, except for the definition of `ultraweakDual`, which does not assume it. Kept with counterexamples: ultraweak closedness of `V` for the predual (the compact operators on `ℓ²`, whose ultraweakly continuous functionals have dual `B(ℓ²)`), and for the quotient norm (the diagonal operators on `ℓ²` with convergent diagonal `g` such that `g 1 = (lim g) / 2`: the functional `g ↦ g 1` has norm `1/2`, and every `T` that represents it has trace `1`); separability of `E` and `F` (operators from `𝕜`, or to `𝕜`) and of `H` (the bounded functions on an uncountable set `I` acting on `ℓ²(I)`, with predual `ℓ¹(I)`); membership in the predual in `exists_trace_comp_eq_of_norm_lt` and `isNormalFunctional_of_mem_predual` (a nonzero functional on `B(ℓ²)` that vanishes on the compact operators); that the subspace is a predual in `Submodule.IsPredual.wStarAlgebra` (`P = 0` for `C([0, 1], ℂ)`).
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
