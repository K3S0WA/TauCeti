WAITING: claude/trace-ideal-extension, claude/trace-closed-domain
Title: feat: traces as densely defined traces on closed ideals

Roadmap: TracesOnCStarAlgebras

This PR shows that a trace `τ` on a C⋆-algebra `B` is the same as a closed two-sided ideal of `B` with a densely defined trace on it, where traces are compared on positive elements. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1.2, "Reduction to the closed domain"; it adds uniqueness to that statement.

- On `B₊`, `τ` is the extension by `∞` of its restriction to the closed domain `I_τ`, the norm closure of `𝔪_τ` (`IsTrace.eqOn_extend_closedDomain`).
- If `τ` is, on `B₊`, the extension by `∞` of a densely defined trace on a closed two-sided ideal `I`, then `I = I_τ` (`IsTrace.eq_closedDomain_of_eqOn_extend`).
- The proof that `τ` is lower semicontinuous iff its restriction to `I_τ` is (`IsTrace.lowerSemicontinuousOn_comp_closedDomain_iff`) now uses the statement for extensions by `∞`. So the correspondence restricts to lower semicontinuous traces.

The mechanism: the domain of the extension by `∞` is the domain of the trace on `I`, which is dense in `I`.

Not here: the correspondence as an equivalence of types; `τ` is only determined on `B₊`.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no traces with values in `[0,∞]` on C⋆-algebras.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — one proof was shortened by using the extension by `∞`. Searched main for the closure of the domain of a trace, and open PRs for trace with closed ideal.
- Q3 Hypotheses: checked — densely defined: the zero ideal and the ideal `B` both give the trace that is `∞` at every nonzero positive element, but the trace on `B` is not densely defined if `B ≠ 0`. Closed: the domain of the trace on `K(H)`, for `H` of infinite dimension, is not closed, and the trace is `∞` at positive operators outside it.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest has about 15 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
