# Review of 7 branches (traces: extension by infinity, GNS, measures), night of 31 December 2026

Read-only review: nothing built, no tree changed, no GitHub writes. Lean marked (not compiled) must be built first.
Heads: 3fb0af3b99, 0fde7f6328, 098fef01bb, 72ca59fbf0, 1438401c08, 9f6cae7398, a65f312b51. Only the top commit of each was reviewed.
**No false, vacuous or circular theorem was found.** The findings are hypotheses that can be dropped or are not accounted for in Q3, and sentences in the texts.

Merge: `git merge-tree` with main 9a5cc9ccf8 gives no conflict for any of the 7, and every Tau Ceti module they import still exists there. All start from 454fb9bf9e, 865 commits behind, so each needs a rebase and a rebuild before opening.
Roadmap quotes: compared with TracesOnCStarAlgebras/README.md; all match in content.
Duplicates: none of the main results was found in Mathlib, on main, or in the keyword index of Jordan's library (keywords: gns, radon, semifinite, riesz, C₀, trace with ideal or extend). One small reuse finding (1.B1).
Not checked: the builds; page numbers in Dixmier 1963 (not opened); the text of other people's open pull requests (title search only); "the linter reports none" in Q4.
WAITING lines must be deleted before opening.

**Ready after the rebase and rebuild:** trace-gns-kernel, trace-gns-bounded. **Ready once their prerequisites have landed:** trace-ideal-correspondence. **Must be changed first:** trace-ideal-extension, radon-trace, radon-trace-riesz, radon-trace-gns.

## 1. trace-ideal-extension (3fb0af3b99): not ready, two small changes
All statements right. Checked by hand: `0 · ∞ = 0` for `c = 0` in homogeneity; the semifiniteness criterion in both directions; the example on `C[0,1]` in Q3; no unit is used.
A1. The example assumes `[T2Space X]` in `vanishingIdeal_ne_top`, `not_isSemifinite_pointTrace`, `not_isDenselyDefined_pointTrace`. The only input, `exists_continuous_one_zero_of_isCompact`, needs `[RegularSpace X]`. Replace `[T2Space X]` by `[RegularSpace X]` in all three (not compiled); it also covers compact R₁ spaces. Then:
   - module docstring: "a locally compact Hausdorff space `X`" → "a locally compact regular space `X` (for example, a locally compact Hausdorff space)";
   - docstring of `vanishingIdeal_ne_top`: "On a locally compact Hausdorff space," → "On a locally compact regular space,";
   - text: "with `X` locally compact Hausdorff, as the roadmap states it," → "with `X` locally compact and regular, which includes the locally compact Hausdorff spaces of the roadmap,".
A2. Q3 does not mention local compactness or the separation axiom. Append to the Q3 line:
   "In the example, `X` locally compact: `C₀(ℚ, ℂ) = 0`, so there `pointTrace` is the zero trace, which is semifinite and densely defined. `X` regular: the same holds on an infinite set whose nonempty open sets are those containing a fixed point."
   (Second example: that set is locally compact and not compact, and every continuous function to `ℂ` is constant.)
B1. `isClosed_vanishingIdeal` repeats the instance `NonUnitalStarAlgHom.isClosed_ker` in Analysis/CStarAlgebra/Hom.lean (kernels of star homomorphisms are closed). Replace the proof by (not compiled; import that module):
   ```
   instance isClosed_vanishingIdeal (x₀ : X) : IsClosed (vanishingIdeal x₀ : Set C₀(X, ℂ)) :=
     inferInstanceAs (IsClosed
       (TwoSidedIdeal.ker (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ ℂ x₀) : Set C₀(X, ℂ)))
   ```
B2. The old example held for every compact `X`; the new non-semifiniteness needs `X` regular. Without A1 this is a visible loss; after A1 a compact space that is not R₁ is still lost. Say so: after "It is replaced by …" add "For compact `X` that is not regular the old statement is not covered."
C. "Target": this is the converse of the roadmap item, as the text says. A scope reviewer may ask why it is needed; the Checks item is the stronger ground and could come first.

## 2. trace-ideal-correspondence (0fde7f6328): ready after trace-ideal-extension and trace-closed-domain
Statements right. `σ` is only assumed densely defined, not a trace, so the theorem is slightly stronger than its docstring. Both Q3 examples are right, also for `B = 0`.
A. None.
B. trace-closed-domain says "For lower semicontinuity at a point outside `I_τ` …" and proves it directly; this branch replaces that proof. If 1 lands before trace-closed-domain, put the short proof there at once, and this branch shrinks to two theorems.
C. First sentence: "is the same as a closed two-sided ideal of `B` with a densely defined trace on it" is proved as existence and uniqueness of the ideal; that `σ` is the restriction of `τ` is immediate and not a lemma. No change needed, since "Not here" says that no equivalence of types is given.

## 3. trace-gns-kernel (098fef01bb): ready
Statements right. Checked by hand: the trace `lim f(t)/t` on `C₀((0, 1])` is a trace with values in `[0, ∞]`, is semifinite (`min(f, nt)` has trace `min(lim f/t, n)`), has `π_τ = 0`, and `τ = 1` at `t`; the trace `∞` on `ℂ` is lower semicontinuous and faithful with `H_τ = 0`. The roadmap does assume lower semicontinuity as well.
A. None.
B. Module docstring: "the trace that is `∞` at every nonzero positive element is faithful and lower semicontinuous, and its GNS space is zero" is a counterexample only for `B ≠ 0`. Insert "on a nonzero C⋆-algebra," after "the trace".
C. `gnsNonUnitalStarAlgHom_apply_eq_zero_of_le` uses nothing about traces: it is `isHereditary_of_isClosed` for the closed ideal `ker π_τ` with `star_mul_self_mem_iff_of_isClosed`. A reuse reviewer may ask for that; the present proof has 4 lines.
C. Dixmier pp. 229–233: page range not checked here.

## 4. trace-gns-bounded (72ca59fbf0): ready
Statements right; roadmap quote exact; `gnsEquiv` on main does need a cyclic vector, as Q2 says.
A. None.
B. `gnsTraceEquiv_toGNS` has no `@[simp]`, while the parallel `gnsIntegralTraceEquiv_toGNS` (branch 7) and `gnsEquiv_apply_coe` on main have it. Add `@[simp]`, or be ready to say why not.
C. Q3 is right that there is nothing to drop: "tracial" is part of the data.

## 5. radon-trace (1438401c08): not ready, text only
Statements right for every Borel measure, also not σ-finite, not regular and infinite on compact sets; `τ_μ` is defined with `∫⁻ ‖f‖`, so no convention for non-integrable functions enters. `linearMap_integralTrace` is on the domain only, where the Bochner integral is the true one. Checked by hand: all Q3 counterexamples, including `p = 0`.
A1. Q1 is wrong about Mathlib: it has `Measure.support_eq_univ`, one direction of `support_eq_univ_iff`. Replace "and `Measure.support` without the statement on full support" by "and `Measure.support_eq_univ`, which is one direction of `support_eq_univ_iff` and is used for it".
A2. Q3 leaves out three hypotheses that are kept. Append to the Q3 line:
   "Open sets measurable: on two points with the trivial σ-algebra and total mass `1`, the lower integrals of the two indicator functions are `0` and that of their sum is `1`, so `τ_μ` is not additive. Positive on nonempty open sets, for faithfulness: the zero measure on `ℝ`. `f` self-adjoint in `posPart_apply`: on two points, for `f` with values `i` and `1`, `f⁺ = 0` by the convention for elements that are not self-adjoint, while `(f x)⁺ = 1` at the second point; the same with `-1` for `negPart_apply`. The order of `A` is star-ordered in `nonneg_iff`: for `X` a point and `A` with the trivial order, `0 ≤ f x` only for `f x = 0`."
   If a hypothesis is not covered in the end, the line must begin with "declined".
B1. Module docstring: "in general unbounded, and the first example of a lower semicontinuous one" is not true of the library: bounded traces and `pointTrace` on main are lower semicontinuous. Replace by "in general unbounded, and it is lower semicontinuous".
B2. Three topics: the order of `C₀(X, A)`, full support, the trace. "One topic per PR": Order.lean (for a general C⋆-algebra `A`) and `support_eq_univ_iff` can each be opened alone and first; a reviewer may ask for it.
B3. "The domain contains `C_c(X)`, the Pedersen ideal of `C₀(X)`, iff it is dense." Add "for `X` locally compact and regular".
C. The example file also proves that the Gaussian lies in `𝔪` (`gaussian_mem_domain`), the other half of the roadmap's Checks item; the text does not mention it.

## 6. radon-trace-riesz (9f6cae7398): not ready, text; one hypothesis to decide
Statements right. "Regular" is Mathlib's: finite on compact sets, outer regular on Borel sets, inner regular on open sets; no σ-finiteness is needed or used. Existence, uniqueness and the envelope are right for non-σ-compact `X`. The Dieudonné example is right (`δ_{ω₁}` is regular, the Dieudonné measure is not).
A1. Q3 begins with "checked" but does not account for local compactness, the Hausdorff axiom, or the hypotheses of the example. Replace the first words "- Q3 Hypotheses: checked — counterexamples for the ones kept." by:
   "- Q3 Hypotheses: declined — `X` is assumed Hausdorff because Mathlib's Riesz–Markov–Kakutani theorem assumes it; no counterexample is given for locally compact regular spaces. In the example, `compactSupportTrace` is densely defined and has the stated envelope on every space, by approximating `f` by `(f - ε)⁺`; the proof given uses the Pedersen ideal and so assumes `X` locally compact Hausdorff. Counterexamples for the others follow. Locally compact: `C₀(ℚ, ℂ) = 0`, so all point masses on `ℚ`, which are regular, have the same trace. Integrable, in `not_lowerSemicontinuousOn_compactSupportTrace`: for `∞` times counting measure on `ℕ` the trace is `∞` at every nonzero positive function, hence lower semicontinuous. For `not_isSemifinite_compactSupportTrace` no counterexample to dropping integrability is given."
   (That last trace is not semifinite, since the supremum over the values that are finite is `0`; I found no counterexample for the semifinite statement, and it may hold without integrability.)
   The three counterexamples already there can stay.
B1. In CompactSupport.lean `[T2Space X]` can at least be `[RegularSpace X]`, which is all that `mem_pedersenIdeal_zeroAtInfty_iff` asks for (not compiled); better, drop both hypotheses with `dense_compactlySupportedIdeal`, and shorten A1 accordingly.
B2. Text: `existsUnique_regular_eqOn_integralTrace` → `IsTrace.existsUnique_regular_eqOn_integralTrace`, as for the other names.
B3. "Here" and "Not here" should name the overlap with trace-regularization: the envelope of a densely defined trace is there a trace for every C⋆-algebra. Add: "That the envelope of a densely defined trace is a trace holds for every C⋆-algebra; here it follows from the measure." (Only if that pull request is open.)
C. Q5 "about 30 lines" is `isTrace_compactSupportTrace`. It is case by case the proof of `IsTrace.extend_coe_top` for the ideal `C_c(X)`, which is not closed, so that theorem does not apply. Worth one comment.

## 7. radon-trace-gns (a65f312b51): not ready, one hypothesis can be dropped
Statements right, also for measures that are not σ-finite: density of `C_c` in `L²` needs only regularity. Both Q3 examples are right (`L²` has dimension two, since the Dieudonné measure takes only the values `0` and `1`).
A1. `[T2Space X]` is not needed: `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` assumes `[R1Space X] [WeaklyLocallyCompactSpace X]`. Replace `[T2Space X]` by `[RegularSpace X]` in `denseRange_sqIntegrableToLp` and in the `variable` line after it (not compiled), as in branch 5. Module docstring and text: "on a locally compact Hausdorff space `X`" → "on a locally compact regular space `X` (for example, a locally compact Hausdorff space)". In Q4 "the separation axiom" stays.
A2. Q3: append
   "Regular space: on an infinite set whose nonempty open sets are those containing a fixed point `p`, again `C₀ = 0`, while the point mass at a point `q ≠ p` is a regular measure with `L² ≠ 0`."
   (Checked: every set is Borel; if `q ∉ A`, the open set `A ∪ {p}` has mass `0`; finite sets are compact.)
   If `[T2Space X]` is kept instead, the line must begin with "declined".
B1. "Not here: that the bicommutant … is `L^∞(X, μ)`, and that the normal extension of `τ_μ` to it is the integral." For a regular measure that is not σ-finite neither is right as written: a Borel set of infinite measure can be locally null, and its indicator function acts as zero on `L²`. Replace by "Not here: the bicommutant of `C₀(X, ℂ)` in the operators on `L²(X, μ)`, and the normal extension of `τ_μ` to it."
C. The roadmap's own sentence (`τ̄(g) = ∫ g dμ`, `M_τ = L^∞(X, μ)` up to multiplication) has the same problem for such measures; it matters for whoever formalizes that item, not here.

## Order
1. trace-gns-kernel, trace-gns-bounded, trace-ideal-extension (independent of each other).
2. radon-trace, then radon-trace-gns; radon-trace-riesz after trace-pedersen as well.
3. trace-ideal-correspondence after trace-closed-domain and trace-ideal-extension.
