Title: feat: traces on the Pedersen ideal

Roadmap: TracesOnCStarAlgebras

This PR compares a trace `τ` on a C⋆-algebra `B` with the Pedersen ideal `Ped(B)`, the smallest dense two-sided ideal. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1.2, "Density", last sentence: "A densely defined trace is finite on `Ped(B)`".

- `τ` is densely defined iff `Ped(B) ⊆ 𝔪_τ`, iff `τ` is finite on the positive elements of `Ped(B)` (`isDenselyDefined_iff_pedersenIdeal_le_domainIdeal`, `isDenselyDefined_iff_forall_mem_pedersenIdeal`). The roadmap's statement is `map_lt_top_of_mem_pedersenIdeal`.
- For a lower semicontinuous trace and `x ≥ 0`, `τ(x) = sup{τ(y) : y ∈ Ped(B), 0 ≤ y ≤ x}` (`eq_iSup_pedersenIdeal`), whether or not `τ` is densely defined. So lower semicontinuous traces that agree on the positive elements of `Ped(B)` are equal on `B₊` (`eqOn_of_eqOn_pedersenIdeal`), and the inequality `σ ≤ τ` can be tested there if `σ` is lower semicontinuous (`le_of_forall_mem_pedersenIdeal`).
- Both use `exists_mem_pedersenIdeal_inter_Icc_lt`: if `σ` is lower semicontinuous at `x ≥ 0` on the positive cone and `t < σ(x)`, then `t < σ(y)` for some `y ∈ Ped(B)` with `0 ≤ y ≤ x`.
- In `PedersenIdeal.lean`: every positive `a` is a norm limit of elements `0 ≤ x ≤ a` of `Ped(B)` (`mem_closure_pedersenIdeal_inter_Icc`).

The mechanism: the first item holds because `𝔪_τ` is a two-sided ideal, dense iff `τ` is densely defined, and `Ped(B)` is contained in every dense two-sided ideal. For the approximation, take `x = f(a)` with `f(t) = max(t - ε, 0)`; the proof on main that `Ped(B)` is dense used the same elements, and both now use one private lemma. The supremum formula is monotonicity in one direction and lower semicontinuity at `x` in the other.

Not here: extension of a trace given on `Ped(B)` to `B`; the case `B = C₀(X)`.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has neither the Pedersen ideal nor traces with values in `[0,∞]` on C⋆-algebras.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — the approximation by cut-offs, formerly inside the proof of `dense_span_cfcₙ`, is now a private lemma with two uses. Searched main for uses of `pedersenIdeal` with traces, and open PRs for Pedersen ideal and trace.
- Q3 Hypotheses: checked — counterexamples for the ones kept. Lower semicontinuity: on `c₀`, the trace equal to `0` on finitely supported positive sequences and to `∞` on the others agrees with the zero trace on `Ped(c₀)`. `τ` a trace in `le_of_forall_mem_pedersenIdeal`: on `c₀`, `σ` the sum and `τ` equal to `σ` on finitely supported sequences and to `0` on the others. `σ` a trace in `eqOn_of_eqOn_pedersenIdeal`: change a lower semicontinuous trace on `c₀` to a smaller value at one positive sequence of infinite support. Densely defined in `map_lt_top_of_mem_pedersenIdeal`: the trace with value `∞` at every nonzero positive element. Positivity: a trace is arbitrary off the positive cone. `σ` is not assumed to be a trace in `le_of_forall_mem_pedersenIdeal`.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest has about 10 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
