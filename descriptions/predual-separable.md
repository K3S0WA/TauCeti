WAITING FOR: claude/von-neumann-predual on main (which waits for claude/trace-class-duality, claude/predual-weak-star-closed and claude/ultraweak-weak-star). Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: von Neumann algebras with separable predual

Roadmap: VonNeumannAlgebras

This PR characterizes the von Neumann algebras with separable predual by their action on the Hilbert space. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "Prove the converse, so that an algebra has separable predual exactly when it has a faithful normal representation on a separable Hilbert space".

- `VonNeumannAlgebra.separableSpace_predual_iff`: the predual of a von Neumann algebra `M` on `H` is separable exactly when `H` has a separable closed subspace `K` that is invariant under `M` and on which `M` acts faithfully. The Hilbert space `H` is arbitrary.
- `Submodule.IsPredual.separableSpace`: a predual of a normed space `V` is separable if it has a separable subset that separates the points of `V`.

The roadmap suggests to use that the unit ball of `M` is compact and metrizable. The proof here takes instead a countable norming subset `D` of `M` for the predual, from main's `IsSeparable.exists_countable_norming`, and countably many vectors `ξ` whose vector functionals are dense among all of them. The space `K` is the closed span of the vectors `d ξ`.

Not here: that the image of `M` in the bounded operators on `K` is again a von Neumann algebra, and that the restriction is a homeomorphism for the ultraweak topologies.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked for separability of preduals and of dual spaces; Mathlib has metrizability of compact subsets of the weak dual, which is not needed.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — a lemma on countable separating sets was replaced by main's `TopologicalSpace.IsSeparable.exists_countable_norming`. I looked for "SeparableSpace" with duals and preduals, for countable norming and separating sets, and in open PRs for "separable dual" and "separable predual". Main has `isCountablyDecomposable_of_separableSpace`, about algebras on a separable space, and no statement on preduals.
- Q3 Hypotheses: declined — `[RCLike 𝕜]` in `Submodule.IsPredual.separableSpace`: the proof uses the Hahn–Banach theorem, and I have neither a proof over other fields nor a counterexample. The other hypotheses are kept because of counterexamples. That `P` is a predual: `V = ℓ¹`, `P` its whole dual `ℓ^∞` and `S` the coordinates. That `S` is separable: `V = ℓ^∞(I)` for uncountable `I` and `S = P = ℓ¹(I)`. That `S` lies in `P`: `V = ℓ¹(ℝ)` with `P = c₀(ℝ)`; `V` embeds in `ℓ^∞(ℕ)`, so countably many functionals separate its points. That `S` separates points: `S = ∅` and the same `V` and `P`. Completeness of `H` is needed to state the characterization.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 35 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
