WAITING: claude/radon-trace, claude/trace-pedersen
Title: feat: densely defined lower semicontinuous traces on C₀(X) are Radon measures

Roadmap: TracesOnCStarAlgebras

This PR shows that the densely defined lower semicontinuous traces on `C₀(X, ℂ)`, for `X` locally compact Hausdorff, are the traces of the regular Borel measures on `X`. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1 "Examples", `C₀(X)` with a Radon measure; this is the converse of the example.

- A densely defined trace `τ` on `C₀(X, ℂ)` is finite on `C_c(X)`, so the Riesz–Markov–Kakutani theorem gives a regular Borel measure (`IsTrace.rieszMeasure`), whose trace agrees with `τ` on functions of compact support (`IsTrace.integralTrace_rieszMeasure_of_hasCompactSupport`).
- On all positive functions, the trace of this measure is the lower semicontinuous envelope of `τ` (`IsTrace.eqOn_integralTrace_rieszMeasure_lowerEnvelope`). It is equal to `τ` iff `τ` is lower semicontinuous (`IsTrace.eqOn_integralTrace_rieszMeasure_iff`).
- A regular Borel measure is determined by its trace (`MeasureTheory.Measure.eq_of_eqOn_integralTrace`, `IsTrace.rieszMeasure_integralTrace`). So every densely defined lower semicontinuous trace on `C₀(X, ℂ)` comes from a unique regular Borel measure (`existsUnique_regular_eqOn_integralTrace`).
- Example: for a measure `μ` finite on compact sets, the map that is `∫ f dμ` for positive `f` of compact support and `∞` for the other positive functions is a densely defined trace, and its envelope is `f ↦ ∫ f dμ` (`compactSupportTrace`, `lowerEnvelope_compactSupportTrace`). For counting measure on `ℕ` this is the first item of the Checks of §1.2: it is not lower semicontinuous, by the sequence `1/(n + 1)²`, and not semifinite.

The mechanism: the Pedersen ideal of `C₀(X, ℂ)` is `C_c(X)`, and a lower semicontinuous trace is determined by its values on the positive elements of the Pedersen ideal.

Not here: the GNS representation of the trace of a measure.

Quality pass:
- Q1 Mathlib duplicates: checked — the measure is Mathlib's `NNRealRMK.rieszMeasure`; Mathlib has the correspondence for functionals on `C_c(X)`, not for traces on `C₀(X)`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main for `rieszMeasure` and for `IsTrace` with `C₀`, and open PRs for trace with Radon and `C₀(X)`.
- Q3 Hypotheses: checked — counterexamples for the ones kept. Densely defined: the trace that is `0` at the functions vanishing at `x₀ ∈ ℝ` and `∞` at the others is lower semicontinuous, and the trace of no measure finite on compact sets. Lower semicontinuity: on `c₀`, the sum at finitely supported positive sequences and `∞` at the others agrees with counting measure on `C_c(ℕ)` and not at `(1/n²)`. Regularity in the uniqueness: on `[0, ω₁]`, the Dieudonné measure and the point mass at `ω₁` have the same integrals of continuous functions.
- Q4 Section variables: checked — the linter reports none unused.
- Q5 Proofs of at most 50 lines: checked — the longest has about 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
