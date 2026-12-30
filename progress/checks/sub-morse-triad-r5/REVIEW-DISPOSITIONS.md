# Review dispositions for note-26A

Final candidate: `e72fecff80c84c899f8d31ca58e86341e5c999a6`.

## Primary threads

### 5072255325 — reuse the existing splice API

**Resolved.** Original `Morse/Cerf/Splice.lean` lines 86–129 (the `Splice` section) and
lines 135–138 (`_root_.ContMDiff.cutoffSplice`) now live in
`Geometry/Manifold/ContMDiff/Splice.lean`. Their statements and proofs are unchanged; the zero/one
normal-form equations additionally carry `@[simp]` for the required external bare-`simp` checks.
The new file has only the public `ContMDiff/LineMap` import. `Morse/Cerf/Splice.lean` publicly
imports it and retains the family-specific uncurried smoothness and birth/death results.

`triadInterpolation` and its four supporting declarations are deleted, with no alias. All remaining
private interpolation statements use
`cutoffSplice χ (boundaryHeight ρ) (fun x ↦ 1 - boundaryHeight ρ x)`. Smoothness uses
`hχ.cutoffSplice hρs.boundaryHeight (contMDiff_const.sub hρs.boundaryHeight)`. The `V₀` germ uses
`cutoffSplice_of_eq_zero`; the `V₁` germ uses `cutoffSplice_eventuallyEq_right`.

`SpliceConsumer.lean` proves the light import's computation, germ, and smoothness API.
`CerfSpliceConsumer.lean` proves public re-export. The relocated family proof uses the public
`cutoffSplice_apply` equation and `ContMDiff.cutoffSplice`, with a comment explaining the function
rewrite; it does not rely on the hidden body.

### 5081376806 — generality and parallel forms

**Resolved.** `InteriorApproximation` uses `[SigmaCompactSpace M]`; only `Excellent` retains
compactness. `have := Manifold.metrizableSpace I M` immediately precedes
`normal_exists_closure_subset`, and `exists_extended_of_approximation` omits sigma-compactness.
Module and theorem documentation now say sigma-compact. `SigmaCompactConsumer.lean` elaborates and
uses the public signature. No compactness instance remains in that section.

The scalar theorem is now
`TauCeti.mul_add_mul_eq_zero_iff_of_pos` for `[Semiring R] [PartialOrder R]
[IsStrictOrderedRing R]`, with `0≤a`, `0≤b`, `0<a+b`, `0≤r`, `0<s` and conclusion
`b*r+a*s=0 ↔ a=0∧r=0`. It has no commutativity, subtraction, linear-order, or `ExistsAddOfLE`
assumption. The zero fibre uses weights `(χ x, 1-χ x)` and the one fibre uses `(1-χ x, χ x)`.
`SemiringConsumer.lean` checks both orders. The old special theorem is deleted.

The additive extension proof is replaced by
`ContMDiff.extend_one_of_mulTSupport_subset_interior` with `[One N]`, proved using
`contMDiff_of_mulTSupport`. Its `@[to_additive]` output has the existing additive name and exact
former signature; `ExtensionConsumer.lean` calls both, so there is only one hand-written proof.

Sigma-compact necessity is **declined**, not asserted without evidence. The semiring sign
hypotheses, the positive sum, `0<s`, the non-strict ordered-semiring alternative, and splice
endpoint hypotheses have compiled counterexamples in `Counterexamples.lean`. `[One N]` is needed
to state `1` and `mulTSupport`; the extension is checked non-vacuously over `ℝ`.

### 5093091543 — deletion and `simp`

**Resolved.** `eventuallyEq_of_tsupport_sub_subset_compl` and its module-docstring entry are
removed. No caller remains, and `Topology/Algebra/Support.lean` is byte-identical to the exact
base, so it is outside the final diff.

`isMorse_comp_subtypeVal_interior_iff` now has `@[simp]`. `SimpConsumer.lean` proves it by bare
`simp`, and also proves both splice zero/one equations by bare `simp`.

## Whole-branch review-tool leads

* `Algebra/Order/Ring/Basic.lean` tactic imports: retained; existing declarations use `linarith`,
  `noncomm_ring`, and `ring`. The new proof itself uses ordinary ordered-semiring lemmas and `simp`.
* `Morse/CriticalPoints.lean` tangent imports: retained unchanged; they supply the manifold
  derivative's tangent-space infrastructure and are not newly introduced by this repair.
* `ContMDiff.extend_one...` docstring: present immediately before `@[to_additive]`; the review
  script's heuristic does not associate that docstring with the declaration. The generated
  additive docstring is also present.
* `cutoffSplice_apply` docstring: no new documentation was required for this moved defining
  equation. The public definition is documented, and the equation is the intended `(rfl)` API.
* Public declarations with no in-branch caller: the multiplicative extension, the interior
  equivalences, the splice API, and the main triad theorems are deliberately public infrastructure
  or main results. External consumers cover the repaired surface; they are not made private.
* Private declarations in `Triad/Existence.lean`: retained private because they encode the specific
  boundary-height seed and approximation. General material is public in its canonical home:
  `cutoffSplice`, the ordered-semiring criterion, and the multiplicative/additive extensions.
* Possible silent unfolding leads: `boundaryHeight_apply` is a named defining equation; the
  one-fibre `show` is an arithmetic equivalence proved by `nlinarith`; `hf_int` proves function
  equality pointwise. The constructor `rfl` for `C` unfolds only its local `let`. The relocated
  Cerf rewrite now has an explicit comment and uses `cutoffSplice_apply`. No `@[expose]` occurs.
* Long-proof/long-step and repeated-block leads: none in the changed declaration set. All 40 final
  declaration spans are at most 47 lines. Two longer Cerf proofs are unchanged from the base and
  are not new or altered declarations.

## Independent evidence audit `jmy9p8rw6`

**Resolved without a source commit.** The audit correctly found that `Counterexamples.lean:53` had
101 characters and had been omitted from the final line check. The proof line was wrapped and the
file replayed successfully. The actual `long_lines.py` was then run over all 8 changed sources and
all 11 external Lean files (19 total), with zero violations. `long-lines-final.log`,
`whole-branch-audit.log`, `final-audit.log`, and the reports were refreshed. The exact TauCeti HEAD
is unchanged and clean. A subsequent declaration-inventory review found that
`mapsTo_criticalPoints_Ioo` had a changed proof and was missing from the quality pass. Its Q1–Q5,
actual current/base/open-PR reuse searches, 7-line span, full signature, and standard-only axiom
report were added. The corrected inventory is 39 source + 1 generated declarations and 24 public
declarations, with no TauCeti source change.

No primary finding, whole-branch review lead, or evidence-review finding remains unresolved.
