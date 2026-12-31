WAITING FOR: claude/trace-class-duality on main. Delete this line before opening.
Title: feat: the ultraweak topology is the weak-* topology of the trace class

Roadmap: VonNeumannAlgebras

This PR compares main's ultraweak topology on bounded operators, which is defined by square-summable vector functionals, with the weak-* topology of trace-class duality. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction", which asks for "weak-star/ultraweak agreement".

- `TauCeti.traceClassUltraweakEquiv`: `X ↦ (T ↦ Tr (X T))` is a linear homeomorphism from the bounded operators `F → E` with the ultraweak topology onto the weak dual of the trace-class operators `E → F`.
- `TauCeti.ContinuousLinearMapUltraweak.continuous_iff_exists_trace_comp_eq`: a linear functional is ultraweakly continuous exactly when it is `X ↦ Tr (X T)` for a trace-class `T`.
- `TauCeti.exists_trace_comp_eq_inner_ampliation`: conversely `Tr (X T) = ∑ₖ ⟪ηₖ, X ξₖ⟫` for square-summable families `ξ` and `η` with `‖ξ‖² ≤ ‖T‖₁` and `‖η‖² ≤ ‖T‖₁`.
- `TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_forall_trace_comp_tendsto`: ultraweak convergence is convergence of `Tr (Xᵢ T)` for every trace-class `T`.

The Hilbert spaces are over `ℝ` or `ℂ` and arbitrary; no separability is assumed.

Not here: subspaces of the bounded operators, and von Neumann algebras.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. I looked for the ultraweak topology and for trace-class operators; Mathlib has neither.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — I looked for "ultraweak" and "trace class". Main's `ContinuousLinearMapUltraweak.continuous_iff_exists_tsum_inner_apply_eq` and `lp.inner_ampliation_apply` are used, and main has no statement that relates the ultraweak topology to the trace.
- Q3 Hypotheses: checked — completeness of `E` and `F` and `[RCLike 𝕜]` are needed to state the results. There are no others; the private rescaling lemma assumes a summable family of nonnegative numbers (for the constant family `1` over `ℕ` and unit vectors the rescaled family is not square-summable; for the family `-1` over one index and a unit vector the bound fails, since the square of a norm is not negative).
- Q4 Section variables: checked — the private lemma omits the inner product of `E`.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
