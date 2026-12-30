# Note-26A repair interface (fixed before Lean edits)

Base worktree: `verify-morse-triad-r5`, branch `pr/sub-morse-triad-r5`, merged HEAD
`b548a8ea5471ac34ab7bef027f082cf3ed46ca9a`. Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`; Lean is `v4.38.0-rc2`.

## Light splice module and exact move

Create `TauCeti/Geometry/Manifold/ContMDiff/Splice.lean`, with the single public import
`TauCeti.Geometry.Manifold.ContMDiff.LineMap`. Its module docstring describes interpolation of two
real functions along a cutoff, computation and germ rules, and preservation of `C^n` regularity.

Move the following declaration statements and proofs unchanged from `Morse/Cerf/Splice.lean` to
that file, in namespace `TauCeti` (the last one is explicitly in `_root_.ContMDiff`), all public:

* original lines 86–129, section `Splice`: `cutoffSplice`, `cutoffSplice_apply`,
  `cutoffSplice_apply_eq`, `cutoffSplice_self`, `cutoffSplice_of_eq_one`,
  `cutoffSplice_of_eq_zero`, `cutoffSplice_eventuallyEq_right`, and
  `cutoffSplice_eventuallyEq_left`; the zero/one equations additionally receive `@[simp]` so the
  required bare-`simp` external tests use the canonical API;
* original lines 135–138: `_root_.ContMDiff.cutoffSplice`. The new file carries only the manifold
  variables needed by this theorem; the old shared variable line remains for the family material.

`Morse/Cerf/Splice.lean` publicly imports `Geometry/Manifold/ContMDiff/Splice.lean`, drops its
now-redundant private `ContMDiff/LineMap` import, and retains `contMDiff_uncurry_cutoffSplice` and
all birth/death material. Its module documentation lists `cutoffSplice` as imported API, not as a
definition owned by that file. A consumer importing only the new light module checks computation
and smoothness; a second consumer importing only `Morse/Cerf/Splice.lean` checks public re-export.

## Triad seed: delete the duplicate, retain only private facts about the canonical expression

Delete private `triadInterpolation`, `triadInterpolation_apply`, `triadInterpolation_of_eq_zero`,
`triadInterpolation_of_eq_one`, and `_root_.ContMDiff.triadInterpolation`. No alias or compatibility
wrapper is added. `Triad/Existence.lean` privately imports `Geometry/Manifold/ContMDiff/Splice.lean`
instead of `ContMDiff/LineMap.lean`.

Every remaining interpolation fact uses the literal expression
`cutoffSplice χ (boundaryHeight ρ) (fun x ↦ 1 - boundaryHeight ρ x)`. Rename the remaining private
facts after their new left-hand side: `cutoffSplice_mem_Icc`, `cutoffSplice_eq_zero_iff`,
`cutoffSplice_eq_one_iff`, `cutoffSplice_eq_zero_iff_mem`, `cutoffSplice_eq_one_iff_mem`, and
`isTriadFunction_cutoffSplice`. Keep `boundaryHeight` and its API private. Smoothness is exactly
`hχ.cutoffSplice hρ.boundaryHeight (contMDiff_const.sub …)`. The germ at `V₀` uses
`cutoffSplice_of_eq_zero`; the germ at `V₁` uses `cutoffSplice_eventuallyEq_right`.

## Weakest signatures and parallel forms

* In `Algebra/Order/Ring/Basic.lean`, replace public
  `TauCeti.one_sub_mul_add_mul_eq_zero_iff` by public
  `TauCeti.mul_add_mul_eq_zero_iff_of_pos` with variables
  `{R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]`, hypotheses
  `0 ≤ a`, `0 ≤ b`, `0 < a + b`, `0 ≤ r`, `0 < s`, and conclusion
  `b * r + a * s = 0 ↔ a = 0 ∧ r = 0`. It needs no commutativity, subtraction, linear order, or
  `ExistsAddOfLE`. Delete the old special form rather than retaining a private duplicate. Apply the
  new theorem with `(a,b) = (χ x, 1 - χ x)` for the zero fibre and `(1 - χ x, χ x)` for the one
  fibre. Update the module's main-result entry.
* In `Triad/Existence.lean`, section `InteriorApproximation` replaces `[CompactSpace M]` by
  `[SigmaCompactSpace M]`. `exists_extended_of_approximation` omits that instance. Immediately
  before `normal_exists_closure_subset`, `exists_relative_approximation` adds
  `have := Manifold.metrizableSpace I M`. The existing open-subset sigma-compact instance and strong
  Morse approximation are reused. Only section `Excellent` retains compactness. Both the module and
  public perturbation docstrings say sigma-compact for this result.
* In `Boundary/Interior.lean`, replace the hand-written additive extension theorem by public
  `ContMDiff.extend_one_of_mulTSupport_subset_interior` with `[One N]`, support
  `mulTSupport (Subtype.val.extend g 1)`, and proof via `contMDiff_of_mulTSupport`. Annotate it with
  `@[to_additive]`, generating the existing additive name and signature
  `ContMDiff.extend_zero_of_tsupport_subset_interior`; do not retain a second proof. Document both
  forms in the module docstring and check both with external consumers.
* Delete public `TauCeti.eventuallyEq_of_tsupport_sub_subset_compl` and its module-docstring entry.
  Current source search finds no caller; the primitive replacement is
  `Filter.eventuallyEq_iff_sub.2 (notMem_tsupport_iff_eventuallyEq.1 …)` if ever needed.
* Add only `@[simp]` to `TauCeti.isMorse_comp_subtypeVal_interior_iff`; its statement and proof are
  unchanged.

## External consumers and scope

Consumers live only in `.scratch/morse-triad-r5/` and use ordinary imports:

1. `SpliceConsumer.lean`: light import, expanded computation, zero/one simplification, germ rule,
   and `ContMDiff.cutoffSplice` application.
2. `CerfSpliceConsumer.lean`: Cerf-only import resolves and uses the same public splice API.
3. `SemiringConsumer.lean`: applies the new ordered-semiring theorem in both weight orders used by
   the triad proof, without commutativity or subtraction assumptions.
4. `ExtensionConsumer.lean`: calls the multiplicative theorem and its generated additive theorem at
   `[One N]` and `[Zero N]` respectively.
5. `SigmaCompactConsumer.lean`: restates and calls the public interior perturbation theorem with
   `[SigmaCompactSpace M]`, not `[CompactSpace M]`.
6. `SimpConsumer.lean`: checks bare `simp` for the interior Morse equivalence and the splice
   zero/one equations.

Changed modules and their recomputed actual direct importers are the only build targets. There is
no full-library build, full verifier, publication, compatibility surface, new roadmap material, or
work on any excluded target.
