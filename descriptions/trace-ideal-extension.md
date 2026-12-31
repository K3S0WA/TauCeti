Title: feat: extension by infinity of a trace on a closed ideal

Roadmap: TracesOnCStarAlgebras

This PR shows that a trace `σ` on a closed two-sided ideal `I` of a C⋆-algebra `B`, extended by `∞` to `B`, is a trace, and says when the extension is lower semicontinuous, densely defined, semifinite or faithful. Target: `TauCetiRoadmap/TracesOnCStarAlgebras/README.md`, §1.2, "Reduction to the closed domain": "`τ` restricts to a densely defined lower semicontinuous trace on `I_τ`, and `τ(x) = ∞` for `x ∈ B₊ \ I_τ`"; this is the construction in the other direction. It also gives the second item of the Checks of §1.2: for a point `x₀` of a locally compact space, the map equal to `0` on the positive functions of `C₀(X)` vanishing at `x₀` and to `∞` on the others.

The extension is `Function.extend ((↑) : I → B) σ ⊤`.

- It is a trace (`IsTrace.extend_coe_top`), with the same finite part, square-integrable elements, domain and linear extension as `σ` (`finitePart_extend_coe_top`, `sqIntegrable_extend_coe_top`, `domain_extend_coe_top`, `IsTrace.linearMap_extend_coe_top`).
- It is faithful iff `σ` is (`isFaithful_extend_coe_top_iff`), and lower semicontinuous on `B₊` iff `σ` is on `I₊` (`lowerSemicontinuousOn_extend_coe_top_iff`).
- It is densely defined iff `I = B` and `σ` is (`isDenselyDefined_extend_coe_top_iff`).
- It is semifinite iff `σ` is and `sup {σ(y) : y ∈ I₊, y ≤ x} = ∞` for every `x ∈ B₊` outside `I` (`isSemifinite_extend_coe_top_iff`). For `σ = 0` this holds only if `I = B` (`isSemifinite_extend_coe_top_zero_iff`).
- Every map that is `∞` on `B₊` outside `I` is, on `B₊`, the extension of its restriction to `I` (`eqOn_extend_coe_top`).

The mechanism: additivity holds because `I` is hereditary, the trace identity because `x⋆x ∈ I` iff `x ∈ I` iff `xx⋆ ∈ I`, and lower semicontinuity because `B ∖ I` is open.

The example `pointTrace` on main was the case of `C(X, ℂ)` with `X` compact, proved directly. It is replaced by `C₀(X, ℂ)` with `X` locally compact Hausdorff, as the roadmap states it, and its properties are now cases of the theorems above. It is also not densely defined.

Not here: that the closure of the domain of a lower semicontinuous trace is a closed ideal outside which the trace is `∞`, and so the correspondence between lower semicontinuous traces on `B` and densely defined ones on closed ideals.

Quality pass:
- Q1 Mathlib duplicates: changed — the values of the extension are taken from `Function.extend_val_apply`; own lemmas for them were removed. Mathlib has no traces with values in `[0,∞]` on C⋆-algebras.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed — `pointTrace` on main is a case of the new theorem, and its separate proofs are gone. Searched main for `IsTrace` with ideals and for `Function.extend`, and open PRs for trace with closed ideal and for `pointTrace`.
- Q3 Hypotheses: checked — `I` closed is what makes `I` a C⋆-algebra. `σ` is assumed to be a trace only where the conclusion is that the extension is one, or uses its linear extension. For semifiniteness the second condition is needed: `σ = 0` on a proper ideal. It does not force `I = B`: on `C[0,1]` with `I = {f : f(0) = 0}` and `σ(f) = ∫ f(t)/t dt` both conditions hold.
- Q4 Section variables: checked — the order and the star order are introduced where they are first used; the linter reports none unused.
- Q5 Proofs of at most 50 lines: checked — the longest has about 35 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
