WAITING: claude/radon-trace
Title: feat: the GNS space of the trace of a measure is L²

Roadmap: TracesOnCStarAlgebras

This PR identifies the GNS representation of the trace `τ_μ(f) = ∫ f dμ` on `C₀(X, ℂ)`, for a regular Borel measure `μ` on a locally compact Hausdorff space `X`. Targets: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, layer Tr2, "Examples", second item ("`(C₀(X), τ_μ)`: `H = L²(X, μ)`"), and §2.1, Checks, second item ("For the Lebesgue trace on `C₀(ℝ)`, `H_τ = L²(ℝ)`, `π_τ` is multiplication, …, and `J_τ` is complex conjugation").

- The GNS space is `L²(X, μ)`: the unitary `MeasureTheory.Measure.gnsIntegralTraceEquiv` sends the class of `f ∈ C₀(X, ℂ) ∩ L²(μ)` to `f` (`gnsIntegralTraceEquiv_toGNS`).
- Under it, `π_τ(f)` is multiplication by `f` (`gnsIntegralTraceEquiv_gnsNonUnitalStarAlgHom`), and `J_τ` is complex conjugation (`gnsIntegralTraceEquiv_gnsConj`).

The mechanism: the norm of the class of `f` is its `L²` norm, and the continuous functions with compact support are dense in `L²(X, μ)`.

Not here: that the bicommutant of `C₀(X, ℂ)` in the operators on `L²(X, μ)` is `L^∞(X, μ)`, and that the normal extension of `τ_μ` to it is the integral.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has the density of compactly supported functions (`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`) and extension of isometries (`LinearEquiv.extendOfIsometry`), both used here, and no GNS space of an unbounded trace.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — multiplication operators are taken from `BoundedContinuousFunction.mulLpL`. Searched main for the GNS space of a functional on `C(X)` or `C₀(X)`, and open PRs for GNS with trace.
- Q3 Hypotheses: checked — `μ` regular: on `[0, ω₁]`, let `μ` be the sum of the Dieudonné measure and the point mass at `ω₁`. The integral of a continuous `f` is `2 f(ω₁)`, so the GNS space is one-dimensional, while `L²(μ)` has dimension two. Locally compact: `C₀(ℚ, ℂ) = 0`, and `L²` of a point mass is not zero.
- Q4 Section variables: checked — local compactness, the separation axiom and regularity are introduced after the lemmas that do not use them; the linter reports none unused.
- Q5 Proofs of at most 50 lines: checked — the longest has about 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
