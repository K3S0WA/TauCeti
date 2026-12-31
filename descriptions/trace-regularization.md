Title: feat: the lower semicontinuous regularization of a trace

Roadmap: TracesOnCStarAlgebras

This PR proves that every trace `τ` on a C⋆-algebra `B` has a largest lower semicontinuous trace below it. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1.2, "Lower semicontinuous regularization (`IsTrace.exists_lowerSemicontinuous_regularization`; Thomsen [WTK], Proposition 4.12)".

- `IsTrace.lowerEnvelope`: the lower semicontinuous envelope `τ_*(x) = lim inf τ(y)`, for `y → x` in `B₊`, is a trace. The envelope of a function on a set is `Set.lowerEnvelope`, on main; its maximality and `τ_* = τ` iff `τ` is lower semicontinuous (`eqOn_lowerEnvelope_iff`) are on main too.
- `IsDenselyDefined.lowerEnvelope`: `τ_*` is densely defined if `τ` is.
- `IsTrace.exists_lowerSemicontinuous_regularization`: the statement with the roadmap's name, collecting these; the trace dominates every lower semicontinuous function below `τ`, not only the traces. The roadmap and Thomsen assume that `τ` is densely defined; here `τ` is any trace.
- `IsTrace.lowerEnvelope_eq_iSup`, in `Combes.lean`: for every trace, the supremum of the positive functionals below `τ` is `τ_*`. Combes's theorem on main is the case `τ_* = τ` and is now deduced from it.
- `IsTrace.tendsto_map_mul_mul_star`: `τ(exe⋆) → τ_*(x)` along contractions `e ∈ 𝔫_τ` with `ex → x`; and `IsTrace.lowerEnvelope_eq_top`: `τ_* = ∞` outside the closure of `𝔫_τ`.
- `CStarAlgebra.tendsto_mul_of_tendsto_mul_mul_star`, in `ApproximateUnit/Basic.lean`: if `e` runs through contractions with `ezz⋆ → zz⋆`, then `ez → z`. The similar lemmas there assume that the `e` are self-adjoint.

The mechanism: only additivity and the trace identity need work. For a contraction `s ∈ 𝔫_τ`, the functional `x ↦ τ(s⋆xs)` is positive, finite and below `τ`, hence below `τ_*`. Take contractions `e ∈ 𝔫_τ` with `ez → z` for every `z` in the closed ideal `J = closure 𝔫_τ`. For `z ∈ J`, `τ((ez)⋆(ez)) = τ(ezz⋆e⋆) ≤ τ_*(zz⋆)`, while each positive functional `ω ≤ τ` satisfies `ω(z⋆z) = lim ω((ez)⋆(ez))`. Together with `lowerEnvelope_eq_iSup` this gives `τ_*(z⋆z) ≤ τ_*(zz⋆)`, and the limit formula for `τ_*` on `J ∩ B₊`, from which additivity follows. At a positive element outside `J`, `τ` is `∞` near it, so `τ_* = ∞`.

Changes to `Combes.lean`: its two private lemmas on separation assumed `r < τ(x)` with `τ` lower semicontinuous and now assume `r < τ_*(x)`. The public statements on main are unchanged.

Not here: the computation of `τ_*` in examples; regularization of weights that are not traces.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no traces with values in `[0,∞]` on C⋆-algebras. Searched it for lower semicontinuous regularization and envelope.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the envelope is main's `Set.lowerEnvelope`, not a new definition. Searched main for regularization and envelope, and open PRs for regularization, lower semicontinuous and Combes. The closure of `𝔫_τ` in `lowerEnvelope_eq_top` is also the closure of `𝔪_τ`; the pull request on the closed domain ideal gives it a name, and the statement will use that name when both are on main.
- Q3 Hypotheses: checked — counterexamples for the ones kept. `IsTrace τ` in `lowerEnvelope_eq_iSup`: on `ℂ`, `τ(t) = min(t, 1)` has only the functional `0` below it. `0 ≤ x` there: at `-1` in `ℂ` the envelope is `∞` and the supremum is `0`. `s ∈ 𝔫_τ` in `map_star_mul_mul_le_lowerEnvelope`: on `c₀`, the trace equal to `0` on finitely supported positive sequences and to `∞` on the others, at `s = x = (1/n)`. `‖s‖ ≤ 1`: the trace `t ↦ t` on `ℂ` with `s = 2`. In `tendsto_map_mul_mul_star`: for `e ∈ 𝔫_τ`, the same trace on `c₀` with `x = (1/n)` and `e_k = (k/(k+n))_n`, where `τ(e_k x e_k) = ∞` and `τ_*(x) = 0`; for `‖e‖ ≤ 1`, the sum on `c₀` with `x = (2^{-n})` and `e_k` equal to `1` up to `k` and to `2^{(k+1)/2}` at `k + 1`, where `e_k x → x` and the traces converge to `τ(x) + 1`; for `ex → x`, `e = 0`; for `0 ≤ x`, a trace is arbitrary off the positive cone, where the envelope is `∞`.
- Q4 Section variables: checked — no unused ones; the linter reports none.
- Q5 Proofs of at most 50 lines: checked — the longest new proof, that `τ_*` is a trace, has about 30 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
