Title: feat: the GNS space of a bounded trace

Roadmap: TracesOnCStarAlgebras

This PR identifies the two GNS spaces of a positive tracial functional `ω` on a C⋆-algebra: that of the functional and that of its trace on the positive cone. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §2.2, "Bounded comparison", first part: "for a positive tracial functional `ω`, `(H_ω, π_ω)` is Mathlib's `PositiveLinearMap.GNS` with its representation".

- `PositiveTracialFunctional.gnsTraceEquiv` is the unitary from `PositiveLinearMap.GNS` to `IsTrace.GNS` that sends the class of `b` to the class of `b` (`gnsTraceEquiv_toGNS`).
- It intertwines the left representations (`gnsTraceEquiv_gnsNonUnitalStarAlgHom`), the right representations (`gnsTraceEquiv_gnsRightNonUnitalStarAlgHom`) and the conjugations (`gnsTraceEquiv_gnsConj`).

The mechanism: every element is square-integrable for a bounded trace, both classes of `b` have norm `ω(b⋆b)^(1/2)`, and both class maps have dense range.

Not here: that the vector functional extends `ω` normally to `π_ω(B)''`.

Quality pass:
- Q1 Mathlib duplicates: checked — the unitary is Mathlib's `LinearEquiv.extendOfIsometry`; Mathlib has no GNS space of a trace.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — `PositiveLinearMap.gnsEquiv` on main compares the GNS space with a representation with a cyclic vector, which a non-unital algebra does not give here directly. Searched main for `IsTrace.GNS` with `PositiveTracialFunctional`, and open PRs for GNS with trace and tracial functional.
- Q3 Hypotheses: checked — none beyond `ω` being a positive tracial functional on a C⋆-algebra; for a functional that is not tracial, the trace, the right representation and the conjugation are not defined.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest has 7 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
