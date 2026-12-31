Title: feat: a semifinite trace is faithful iff its GNS representation is injective

Roadmap: TracesOnCStarAlgebras

This PR computes the kernel of the GNS representation `π_τ` of a trace `τ` on a C⋆-algebra. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §2.2, "Normal extension theorem", last sentence: "Consequently `τ` is faithful iff `π_τ` is injective".

- For `τ` semifinite, `π_τ` is injective iff `τ` is faithful (`IsTrace.injective_gnsNonUnitalStarAlgHom_iff`). The roadmap assumes lower semicontinuity as well; it is not needed.
- For `τ` semifinite and lower semicontinuous, `π_τ(a) = 0` iff `τ(a⋆a) = 0` (`IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero_iff`). One direction holds for every trace (`IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero`).
- For `τ` lower semicontinuous and `x ∈ 𝔫_τ`, `π_τ(x) = 0` iff `Λ_τ(x) = 0` (`IsTrace.gnsNonUnitalStarAlgHom_apply_eq_zero_iff_toGNS_eq_zero`).

The mechanism: if `π_τ(a) = 0`, then `π_τ(b) = 0` for every `b` with `b⋆b ≤ a⋆a`, and by semifiniteness `τ(a⋆a)` is the supremum of the finite values `τ(b⋆b)` for such `b`. If `τ` is faithful, `0 = π_τ(b) Λ_τ(b⋆) = Λ_τ(b b⋆)` gives `b = 0`. If `τ` is lower semicontinuous, the vectors `π_τ(x) Λ_τ(y)` are dense, and `Λ_τ(b)` is orthogonal to them. The normal extension of `τ` to `π_τ(B)''`, from which the roadmap deduces the statement, is not used.

Not here: the normal extension.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has the GNS construction for positive functionals, not for unbounded traces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main for uses of `gnsNonUnitalStarAlgHom` with injectivity and kernels, and open PRs for GNS with trace and faithful.
- Q3 Hypotheses: checked — counterexamples for the ones kept. Semifinite: on `ℂ`, the trace that is `∞` at every `x > 0` is faithful and lower semicontinuous, and `H_τ = 0`. Lower semicontinuous: on `C₀((0, 1])`, `τ(f) = lim f(t)/t` along an ultrafilter at `0` is semifinite; `π_τ` is zero, and `τ(f) = 1` for `f(t) = t`.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest has about 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
