Title: feat: the trace on C₀(X) given by a measure

Roadmap: TracesOnCStarAlgebras

This PR defines the trace `τ_μ(f) = ∫ f dμ` on `C₀(X, ℂ)` for a Borel measure `μ` and computes its domains and regularity properties. Targets: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1 "Examples", `C₀(X)` with a Radon measure; §1.1 Checks, second item (functions on `ℝ` that are square-integrable but not integrable); §3.4, Radon measures: `J_p = C₀(X) ∩ L^p(μ)` with `‖f‖_{τ,p} = ‖f‖_{L^p}`.

- `MeasureTheory.Measure.integralTrace μ` is a trace (`isTrace_integralTrace`), lower semicontinuous for every `μ` (`lowerSemicontinuous_integralTrace`).
- Its gauges are the `L^p` norms (`traceGauge_integralTrace`). So `{f : τ_μ(|f|^p) < ∞}` is `C₀ ∩ L^p` (`mem_powIntegrable_integralTrace_iff`), `𝔫` is `C₀ ∩ L²` (`mem_sqIntegrable_integralTrace_iff`) and `𝔪` is `C₀ ∩ L¹` (`mem_domain_integralTrace_iff`). The linear extension to `𝔪` is the integral (`linearMap_integralTrace`).
- On a locally compact regular space, it is densely defined iff `μ` is finite on compact sets (`isDenselyDefined_integralTrace_iff`), and faithful iff the support of `μ` is `X` (`isFaithful_integralTrace_iff`). One direction of each holds on every space (`isDenselyDefined_integralTrace`, `isFaithful_integralTrace`).
- In `ZeroAtInfty/Order.lean`: for a C⋆-algebra `A` and any order making `C₀(X, A)` a star-ordered ring, that order is the pointwise one (`ZeroAtInftyContinuousMap.nonneg_iff`, `le_iff`), and positive part, negative part and absolute value are computed pointwise.
- In `Measure/Support.lean`: `μ.support = univ` iff `μ` is positive on nonempty open sets (`support_eq_univ_iff`).
- Example on `C₀(ℝ, ℂ)` with Lebesgue measure: `(1 + x²)^(-1/2)` lies in `𝔫` and not in `𝔪` (`invSqrt_mem_sqIntegrable`, `invSqrt_notMem_domain`).

The mechanism: lower semicontinuity is Fatou's lemma. For the domains, `|f|^p` is computed pointwise, since evaluation at a point is a star homomorphism and commutes with the functional calculus. The domain contains `C_c(X)`, the Pedersen ideal of `C₀(X)`, iff it is dense.

Not here: that every densely defined lower semicontinuous trace on `C₀(X, ℂ)` is of this form; the GNS representation; measures with values in matrices.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has the integral as a positive functional on `C_c(X)` and no traces with values in `[0,∞]`; it has no order on `C₀(X, A)`, and `Measure.support` without the statement on full support.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main for `IsTrace` with `C₀`, `ZeroAtInfty` with order, `support_eq_univ`, and open PRs for trace with Radon, `C₀(X)`, lower semicontinuous, and for the order of functions vanishing at infinity.
- Q3 Hypotheses: checked — counterexamples for the ones kept. Finite on compact sets: `∞` times Lebesgue measure. Local compactness in both equivalences: `C₀(ℚ, ℂ) = 0`, so the traces of the counting measure and of the zero measure are densely defined and faithful, while counting measure is infinite on `{0} ∪ {1/n}` and the zero measure has empty support. Regularity: on an infinite set with a point `p` whose nonempty open sets are those containing `p`, again `C₀ = 0`; take `∞ · δ_p` and `0`. `p > 0`: `|f|^0` is `0`, so for `p = 0` the gauge is `1` and `τ_μ(|f|^p) < ∞` for every `f`, while Mathlib's `L⁰` norm is `0` and membership in `L⁰` asks for a support of finite measure.
- Q4 Section variables: checked — the order of `C₀(X, ℂ)` and measurability are omitted where not used; the linter reports none unused.
- Q5 Proofs of at most 50 lines: checked — the longest has about 25 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
