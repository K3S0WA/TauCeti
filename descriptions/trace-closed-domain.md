Title: feat: reduction of a trace to its closed domain

Roadmap: TracesOnCStarAlgebras

For a trace `τ` on a C⋆-algebra `B`, this PR defines the closed domain `I_τ`, the norm closure of the domain `𝔪_τ`, and shows that `τ` is determined by its restriction to `I_τ`. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1.2, "Reduction to the closed domain".

- `IsTrace.closedDomain` is a closed two-sided ideal. It contains `𝔪_τ` and `𝔫_τ`.
- `τ(x) = ∞` for every positive `x ∉ I_τ` (`map_eq_top_of_notMem_closedDomain`), and `I_τ` is the smallest closed two-sided ideal with this property (`closedDomain_le_iff`).
- The restriction of `τ` to `I_τ` is densely defined (`isDenselyDefined_comp_closedDomain`). It is a trace by `IsTrace.comp`, on main.
- `τ` is lower semicontinuous iff its restriction to `I_τ` is (`lowerSemicontinuousOn_comp_closedDomain_iff`).
- `I_τ = B` iff `τ` is densely defined (`closedDomain_eq_top_iff`).

The roadmap states the reduction for lower semicontinuous traces; here only the statement on lower semicontinuity mentions that property.

The mechanism: a positive `x` with `τ(x) < ∞` lies in `𝔪_τ`, which gives the value `∞` outside `I_τ`. The restriction is densely defined because `𝔪_τ ⊆ 𝔫_τ` is dense in `I_τ` and a trace is densely defined as soon as its square-integrable elements are dense (on main). For lower semicontinuity at a point outside `I_τ`, `τ` is `∞` on the positive elements of the open set `B ∖ I_τ`; at a point of `I_τ`, the values outside `I_τ` are `∞` and do no harm.

Not here: the converse construction, the extension by `∞` of a trace given on a closed ideal; and the computation of `I_τ` in examples.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no traces with values in `[0,∞]` on C⋆-algebras. Searched it for the closure of two-sided ideals and for traces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the closure of a two-sided ideal, the C⋆-algebra structure on a closed ideal and the domain ideal are reused from main. Searched main for closures of the domain and for traces with value `∞` outside an ideal, and open PRs for closed domain, trace and lower semicontinuous.
- Q3 Hypotheses: checked — counterexamples for the ones kept. `x ∉ I_τ`: the trace `t ↦ t` on `ℂ` at `1`. `0 ≤ x`: a trace is arbitrary off the positive cone. `J` closed in `closedDomain_le_iff`: on `c₀`, the trace equal to `0` on finitely supported positive sequences and to `∞` on the others, with `J` the finitely supported sequences. No result assumes that `τ` is densely defined or lower semicontinuous.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest has about 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
