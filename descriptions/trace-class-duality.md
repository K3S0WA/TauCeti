Title: feat: the dual of the trace class is the space of bounded operators

Roadmap: VonNeumannAlgebras

This PR proves trace-class duality for operators between Hilbert spaces over `ℝ` or `ℂ`. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "Identify `B(H)` isometrically with the dual of trace class by the pairing `(x,h) ↦ Tr(xh)`." The trace class is the one on main, `(traceClass 𝕜).operatorGauge E F`.

- `TauCeti.traceClassDualEquiv`: the map that sends a bounded operator `X : F → E` to the functional `T ↦ Tr (X T)` on the trace-class operators `T : E → F` is a linear isometric equivalence onto the dual. The Hilbert spaces are arbitrary.
- `TauCeti.inner_traceClassDualEquiv_symm_apply`: the operator that represents `φ` has the matrix coefficients `⟪y, X x⟫ = φ (⟪y, ·⟫ x)`.
- `TauCeti.exists_hasSum_traceClassRankOne`: a trace-class operator is a sum of rank-one operators `⟪uₖ, ·⟫ vₖ`, convergent in the trace norm, with `∑ ‖uₖ‖ ‖vₖ‖ ≤ ‖T‖₁`. So rank-one operators span a dense subspace (`dense_span_range_traceClassRankOne`), continuous semilinear maps on the trace class are determined by them, and the trace class of separable Hilbert spaces is separable. The rank-one operator depends continuously on both vectors jointly (`continuous_traceClassRankOne`).
- An instance: the bounded operators on a complex Hilbert space form a `WStarAlgebra`.

Not here: the comparison with the ultraweak topology, and preduals of von Neumann algebras other than `B(H)`.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked for trace-class and nuclear operators and for instances of `WStarAlgebra`; Mathlib has only the definition of the latter.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — I looked for the trace pairing, the dual of the trace class, density of rank-one operators in the trace norm, and instances of `WStarAlgebra`. Main has the isometric embedding `SchattenClass.tracePairing` of `S_p` in the dual of `S_q`; at `q = 1` it covers the compact operators. New here are all bounded operators, surjectivity and the formula for the inverse. Main also has `SchattenClass.dense_setOf_rank_le`, density of the finite-rank operators; here it is the rank-one operators whose span is dense, with a series that attains the norm. The inequality `enorm_trace_comp_le_mul_nuclearENorm`, the ideal property `comp_comp_mem_traceClass` and the series `exists_hasSum_rankOne_of_mem_traceClass` are used. No open PR found by the searches "trace class", "trace duality", "nuclear operator" and "WStarAlgebra" has the duality.
- Q3 Hypotheses: checked — completeness of `E` and `F` and `[RCLike 𝕜]` are needed to state the results, since main defines the trace class for Hilbert spaces only. Kept with counterexamples: summability in `hasSum_traceClassRankOne` (the operators `±(1/n) ⟪eₙ, ·⟫ eₙ` on `ℓ²` sum to `0` in the operator norm but are not summable in the trace norm); separability of each space (trace-class operators `𝕜 → F` form a copy of `F`, trace-class operators `F → 𝕜` one of its dual); `[T2Space G]` in `continuousLinearMap_ext_traceClassRankOne` (for `G` indiscrete every linear map is continuous, and the finite-rank operators are a proper subspace if both spaces are infinite-dimensional).
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
