# TauCeti#70404 round-4 repair (A)

## Result

Implemented all six findings of twenty-first-note A on branch
`pr/sub-morse-triad-r4`, commit `2b17246dab9`. The commit's parent is the required
merged head `d25cc93abde85041885cb2cfda89bb8ee4e5f67b`; the merge was not redone.
Only four files under `TauCeti/` were changed in this repair. The worktree is clean.
No coordinator record was edited, and there was no full-library build, push, or
publication.

1. `Triad/Existence.lean` now applies
   `ContMDiffMap.exists_isMorse_mem_ball_sub_compl` to the restriction of `F₀` to
   `I.interior M`, with `C = Subtype.val ⁻¹' closure U`, tolerance
   `min (F₀ x) (1 - F₀ x)`, and the empty strong control. Sigma-compactness of the
   interior is derived inside the proof using `Manifold.sigmaCompactSpace_opens` and
   compactness of `M`. The compact cover, `K`, `hcover`, `hgK`, `hgval`, `hgc`,
   `mem_Ioo_of_approximation`, and `isMorse_of_approximation` are gone. The support
   bound uses `closure_minimal` and `Function.support_extend_zero_subset`.
2. `ContMDiff.triadInterpolation` is proved by `ContMDiff.lineMap`; the `LineMap`
   import is used and the obsolete direct support import is removed.
3. The public scalar criterion is now
   `TauCeti.one_sub_mul_add_mul_eq_zero_iff`, with independent positive second
   endpoint `s`. Both special forms were deleted. The zero interpolation case sets
   `s = 1 - r`; the one case applies the criterion to `1 - a`.
4. `IsTriadFunction.mem_Ioo_iff` characterizes values in `(0,1)` by absence from
   `V₀ ∪ V₁`, with no boundary hypothesis. `mem_Ioo_of_mem_interior` follows from it.
5. The extension theorem and module documentation now say that the input and output
   are `C^n`, not “smooth”.
6. The `mem_first_end_of_chi_eq_and_rho_eq_zero` docstring states all and only the
   actual hypotheses, including that nothing is assumed on `V₀`.

All 100-character and `git diff --check` checks pass. No changed proof exceeds 50
lines; the longest is 34 lines. Searches found no remaining consumer of either
deleted scalar lemma or of the two deleted approximation helpers.

## Quality pass text for the pull request

Quality pass:
- Q1 Mathlib duplicates: checked — searched the pinned Mathlib by name and statement
  for `one_sub_mul_add_mul_eq_zero_iff`, `IsTriadFunction.mem_Ioo_iff`, affine line
  maps on manifolds, global relative Morse approximation, and support extension.
  Reused `ContMDiff.lineMap`, `ContMDiffMap.exists_isMorse_mem_ball_sub_compl`, and
  `Function.support_extend_zero_subset`; no duplicate of either new declaration was
  found.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main by the two
  names and by the independent-endpoint formula and the triad endpoint criterion.
  GitHub open-PR searches for `one_sub_mul_add_mul_eq_zero_iff` and `mem_Ioo_iff`
  returned zero results. The open-PR `triad` search returned this PR and unrelated
  uses of “triadic”, not a duplicate. Main's global approximation and line-map APIs
  are used rather than duplicated.
- Q3 Hypotheses: declined for the previously documented broad hypotheses, with the
  new and changed scalar bounds checked by the counterexamples below.
  - Declined, as in the preceding review round: the topological/manifold hypotheses
    on `W`; equality with, or inclusion in, the boundary in the existence theorems;
    the premises of the private approximation lemmas whose conclusions are
    existential; `CommRing` and `IsStrictOrderedRing` in the scalar criterion; and
    `PartialOrder` against a preorder.
  - For `(1-a)r+as=0 ↔ a=0 ∧ r=0`, removing respectively `0 ≤ a`, `a ≤ 1`,
    `0 ≤ r`, and `0 < s` gives `(a,r,s)=(-1,1,2)`, `(2,2,1)`, `(1/2,-1,1)`, and
    `(1,1,0)`. In each case every other bound holds, the left side is true, and the
    right side is false. These values were checked with exact rational arithmetic.
  - `mem_Ioo_of_mem_interior` keeps its boundary inclusion: on `[0,1]`, take
    `V₀={1/2}`, `V₁=∅`, and `f(x)=(x-1/2)^2`. This is a triad function, but at the
    interior point `1/2` its value is not in `(0,1)`. The new `mem_Ioo_iff` itself
    needs no such hypothesis.
  - The two regularity inputs to `ContMDiff.triadInterpolation` are kept: with
    `ρ=0`, a discontinuous `χ` makes the interpolation discontinuous; with `χ=0`, a
    discontinuous `ρ` does so.
  - For the private interpolation criteria, `ρ=-log 2` and `χ=1/3` (zero case) or
    `χ=2/3` (one case) shows why `0 ≤ ρ` is kept. With `ρ=log 3`, `χ=2` violates the
    zero criterion and `χ=-1` violates the one criterion, so the cutoff bounds are
    kept.
  - The global approximation deletes `K`, `hcover`, `hgK`, `hgval`, and `hgc` rather
    than retaining proof-only data. `CompactSpace M`, `IsManifold I ∞ M`, and
    `T2Space M` are omitted from the extension helper where they are unnecessary.
- Q4 Section variables: checked — unused variables are omitted explicitly, including
  `T2Space M` from `exists_extended_of_approximation`; the build with warnings as
  errors reports no unused-section-variable finding.
- Q5 Proofs of at most 50 lines: checked — the longest changed proof is 34 lines.

## Verification on the exact head and base

Exact base: `58c8fb57844d6e72b242340b412a83c4f991e3bb`.
Exact head: `2b17246dab9c14de2e45b1b9cffdaf66db78a8d9`.

- Scoped build with warnings as errors: **PASS**. The requested scope was the four
  modules changed in round 4 and all 59 of their direct importers (62 targets,
  listed in `importers.txt`). The resumed final command completed 19,526 jobs
  including dependencies: `Build completed successfully`. This was not a full build.
- Exact-base axiom check: **PASS**, seven changed PR modules, 339 compiled
  declarations, zero violations; standard axioms only.
- Exact-base lint: **PASS**, seven changed PR modules, 331 declarations, zero
  findings. This included source guards, headers, dot notation, documentation, and
  environment linters.
- Scoped module-system audit: **PASS**, all 62 selected modules opt into the module
  system.
- The first combined `lake test` invocation passed its axiom phase but its legacy
  unscoped module-system executable reported missing `.olean` files for unrelated,
  unbuilt modules. The supported current `module-system --scoped` phase was then run
  against the explicit 62-module list and passed, avoiding a full-library build.
- All direct importers were built, providing the external-consumer check. The four
  Q3 scalar counterexamples were evaluated with exact rational arithmetic.
