# TauCeti#70404 review round 3 repair report

## Commit and scope

- Branch: `pr/sub-morse-triad-r3`.
- Current clean committed head: `156221e1ca426d83cb815aa121e2f9534e7a44f2`.
- Merge head at start: `5d1114ddbb9089618b52ab06c62afda3c67eba79`.
- Exact upstream base for scoped checks: `889d196cf3a0de6adc10f4af973ade7627be7052`.
- Repair commits: `1f78476910207d52d6a34b3d22c4181c5c0967fa`, `d20b09c7f7ce617829aafe9f54cb7b19f474ae22`, and the head above. The latter two are explicit span corrections to the same helper.
- Seven changed files, no new files:
  - `TauCeti/Algebra/Order/Ring/Basic.lean`
  - `TauCeti/Geometry/Manifold/Boundary/Interior.lean`
  - `TauCeti/Geometry/Manifold/Morse/CriticalPoints.lean`
  - `TauCeti/Geometry/Manifold/Morse/Interior.lean`
  - `TauCeti/Geometry/Manifold/Morse/Triad/Basic.lean`
  - `TauCeti/Geometry/Manifold/Morse/Triad/Existence.lean`
  - `TauCeti/Topology/Algebra/Support.lean`
- No coordinator records, driver files, external CI, publication, collar, gluing, handle theory, new axioms, `sorry`, `native_decide`, `set_option`, or library consumer/check/example files were added.

## Statement audit against the fourteenth note

1. **General interior restriction.** Added public `ModelWithCorners.contMDiffAt_comp_subtypeVal_interior_iff` for arbitrary nontrivially normed `𝕜`, target manifold `N`, and smoothness exponent `n`, with no `IsManifold` premise. Added public `ModelWithCorners.contMDiff_comp_subtypeVal_interior_iff`, again without `IsManifold`. The subtype inclusion is explicitly typed in the global statement only to fix its charted-space instance; this is the same function as in the note. The pointwise proof uses `contMDiffAt_iff_source`, `comp_subtypeVal_comp_extChartAt_symm_eventuallyEq`, `extChartAt_interior_apply`, and the fact that `range I` is a neighbourhood at an interior point. The global result follows pointwise using openness of the interior.
2. **Manifold removal.** `ContMDiff.extend_zero_of_tsupport_subset_interior` no longer has `[IsManifold I n M]` and concludes through the new pointwise equivalence. `isMorse_comp_subtypeVal_interior_iff` uses the global equivalence; `TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition` is removed from `Morse/Interior.lean`.
3. **Critical points.** `TauCeti.criticalPoints_const_sub` is now in `Morse/CriticalPoints.lean`, immediately after `criticalPoints_neg`, with `@[simp]` and the required docstring: “The functions `c - f` and `f` have the same critical points.” The old declaration in `Triad/Existence.lean` is deleted.
4. **Private interpolation.** `boundaryHeight`, `triadInterpolation`, their evaluation/bounds/smoothness/fibre/critical-point lemmas, `ContMDiff.boundaryHeight`, `ContMDiff.triadInterpolation`, `notMem_criticalPoints_boundaryHeight`, and `isTriadFunction_triadInterpolation` are private. `boundaryHeight_eq_zero` and unused `boundaryHeight_pos` are deleted. The fibre lemmas are renamed to `triadInterpolation_eq_zero_iff_mem` and `triadInterpolation_eq_one_iff_mem`. The derivative equality is literally `funext fun y ↦ boundaryHeight_apply ρ y`; both smoothness proofs first rewrite by the relevant evaluation equation. Documentation states `1 - exp (-ρ)`, the `[0,1)` bound for nonnegative `ρ`, and the roles of the boundary-defining function and cutoff. The module documentation contains the construction sentence. Only `IsClosed.exists_isTriadFunction`, `IsTriadFunction.exists_isTriadFunction_isMorseOn_interior`, and `IsClosed.exists_isTriadFunction_isExcellent` remain public among the existence constructions; the last has the required compact-Hausdorff docstring.
5. **Triad constructor.** Replaced the old root declaration by public `TauCeti.IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo`. `hf₀` is its first explicit argument. The open set and three associated premises are replaced by the single `f =ᶠ[𝓝ˢ (I.boundary M)] f₀`. Its proof has the requested local `key`; the two fibres use `key` followed by `hf₀.apply_eq_zero_iff` and `hf₀.apply_eq_one_iff`. The approximation caller converts its open-neighbourhood equality to the new single premise.
6. **Ordered rings.** Both `one_sub_mul_add_mul_one_sub_eq_{zero,one}_iff` now use `[CommRing R] [PartialOrder R] [IsStrictOrderedRing R]`. Docstrings and the module entry state `0 ≤ a ≤ 1` and `0 ≤ r < 1`, without “cutoff” or “height”. Numerical counterexamples for every bound are checked below.
7. **Support.** The body is exactly the requested `Filter.eventuallyEq_iff_sub.2 (notMem_tsupport_iff_eventuallyEq.1 fun hxT ↦ h hxT hx)`.

## Quality pass

- Q1 Mathlib duplicates: **checked** — searched the pinned Mathlib source by the new names and by statement fragments for interior restriction, boundary eventual equality, constant subtraction of critical points, the ordered interpolation identities, and support subtraction. No existing or more general declaration was found. The private interpolation was already the construction in this PR, not a copied parallel API.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — searched exact upstream `889d196cf3a0de6adc10f4af973ade7627be7052` and all 14 local remote/open-PR refs by exact names, plus current Tau Ceti by statement shape. The exact base has no matches. Only the original declarations on `omm/pr/sub-morse-triad`, which this repair replaces, matched. Full command output is in `duplicate-search.log`.
- Q3 Hypotheses: **declined** — every changed declaration is covered below. Fixed-conclusion mathematical premises have checked counterexamples or are necessary to elaborate the statement. Noncommutative-ring and existential-witness generalizations are explicitly declined with reasons rather than claimed checked.
- Q4 Section variables: **checked** — inspected signatures and section blocks. No new `IsManifold` or unrelated instance is captured. The manifold/target classes are required by `ModelWithCorners`, `ContMDiff`, the interior charted-space instance, or the stated predicate. Existing `omit [TopologicalSpace W]` and `omit [CompactSpace M]` scopes are retained. No new section-level instance was introduced.
- Q5 Proofs of at most 50 lines: **checked** — Python character counting covered every changed declaration, including private declarations and the proof-only approximation change. All full spans including docstrings are at most 50; `exists_extended_of_approximation` is exactly 50. All seven source files and all three consumer files have no line over 100 Unicode characters. See `character-spans-preflight.log`.

### Q3 common typeclass audit

For the two interior equivalences, `[NontriviallyNormedField 𝕜]`, the normed additive group/space structures on source and target models, the topological spaces and charted-space structures are **checked — needed to state** `ModelWithCorners` and `ContMDiff`. `[FiniteDimensional 𝕜 E]` is **checked — needed to state** the left side through the interior charted-space instance. There is deliberately no `IsManifold`. For `criticalPoints_const_sub`, the corresponding real normed-model and charted-space classes are needed to state `criticalPoints`; `c` and `f` are data, not hypotheses. For the Euclidean-seed declarations, the half-space charted-space structure is needed to state boundary defining functions and triad smoothness. The omitted topological/manifold classes are not reintroduced.

The two general interior equivalences and `isMorse_comp_subtypeVal_interior_iff` add no propositional premises beyond these classes and their function/point data. For `ContMDiff.extend_zero_of_tsupport_subset_interior`, `[Zero N]` is **checked — needed to state** `Subtype.val.extend g 0`. `hg` is **checked** — on `M=ℝ`, take a discontinuous `g` supported at the origin; its support lies in the interior, and the extension is the same discontinuous function, so both `hg` and the conclusion fail. `hs` is **checked** — on `M=[0,1]`, take `g=1` on the interior. It is smooth, the extension has support `[0,1]` and is discontinuous at a boundary point, so the support inclusion and conclusion fail.

### Q3 numerical ordered-ring counterexamples

For every row, the expression is `(1-a)r+a(1-r)`. It equals the indicated target while the right-hand conjunction is false, and all other bounds hold. Exact rational evaluation was performed in Python.

| lemma | omitted bound | `a` | `r` | expression | other bounds |
|---|---|---:|---:|---:|---|
| zero | `0 ≤ a` | `-1` | `1/3` | `0` | `a≤1`, `0≤r<1` |
| zero | `a ≤ 1` | `2` | `2/3` | `0` | `0≤a`, `0≤r<1` |
| zero | `0 ≤ r` | `1/3` | `-1` | `0` | `0≤a≤1`, `r<1` |
| zero | `r < 1` | `1` | `1` | `0` | `0≤a≤1`, `0≤r` |
| one | `0 ≤ a` | `-1` | `2/3` | `1` | `a≤1`, `0≤r<1` |
| one | `a ≤ 1` | `2` | `1/3` | `1` | `0≤a`, `0≤r<1` |
| one | `0 ≤ r` | `2/3` | `-1` | `1` | `0≤a≤1`, `r<1` |
| one | `r < 1` | `0` | `1` | `1` | `0≤a≤1`, `0≤r` |

`CommRing` is **declined** for a noncommutative generalization: the review requests the order weakening, while the present normalization/tactic proof is commutative; no false noncommutative statement is claimed. `PartialOrder` is the requested replacement for `LinearOrder`; a preorder-only version is **declined** because the proof and requested API use partial-order equality/strict-bound reasoning. `IsStrictOrderedRing` is retained for the positive-product steps; weakening that class is **declined** rather than presenting an unchecked ordered-ring countermodel.

### Q3 private scalar/interpolation declarations

- `boundaryHeight`, `triadInterpolation`, `boundaryHeight_apply`, `triadInterpolation_apply`, `boundaryHeight_lt_one`, and `boundaryHeight_eq_zero_iff`: **checked** — no propositional hypotheses; the scalar function arguments are necessary data. No topological instance is captured by the elementary lemmas.
- `triadInterpolation_of_eq_zero`: **checked** — without `χx=0`, take `ρx=0`, `χx=1`; the two sides are `1` and `0`.
- `triadInterpolation_of_eq_one`: **checked** — without `χx=1`, take `ρx=0`, `χx=0`; the two sides are `0` and `1`.
- `ContMDiff.boundaryHeight hρ`: **checked** — on `M=ℝ`, a discontinuous scalar `ρ` makes the conclusion fail; smoothness of `χ` is not present. Since `ρ=-log(1-boundaryHeight ρ)` and `boundaryHeight ρ<1`, continuity of the conclusion would imply continuity of `ρ`.
- `ContMDiff.triadInterpolation hρ hχ`: **checked** — with smooth `χ=0`, discontinuous `ρ` gives a discontinuous interpolation, so `hρ` is necessary. With `ρ=0`, the interpolation is definitionally `χ` through its equation lemma, so a discontinuous `χ` refutes dropping `hχ`.
- `boundaryHeight_nonneg hx`: **checked** — `ρx=-1` gives `1-exp(1)<0`.
- `triadInterpolation_mem_Icc hρ hχ`: **checked** — dropping `hρ`, use `ρx=-1`, `χx=0`; the value is negative. Dropping `hχ`, use `ρx=0`, `χx=2`; the value is `2`.
- `triadInterpolation_eq_zero_iff hρ hχ`: **checked** — dropping `hρ`, put `ρx=-1`, `r=1-e`, and `χx=(e-1)/(2e-1)∈[0,1]`; the expression is zero but the conjunction is false. Dropping `hχ`, put `ρx=log 3`, so `r=2/3`, and `χx=2`; again the expression is zero and the conjunction false.
- `triadInterpolation_eq_one_iff hρ hχ`: **checked** — dropping `hρ`, put `ρx=-1` and `χx=e/(2e-1)∈[0,1]`; the expression is one and the conjunction false. Dropping `hχ`, put `ρx=log 3` and `χx=-1`; the expression is one and the conjunction false. These formulas were numerically checked.
- `notMem_criticalPoints_boundaryHeight hd`: **checked** — on `M=ℝ`, `ρ=0` has zero derivative and the constant boundary height is critical at every point.

### Q3 fixed-conclusion triad/support declarations

- `IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo`:
  - `hf₀`: **checked** — on `[0,1]`, with the usual ends, take `f=f₀=2x-x²`. All other premises hold, including strict interior values, but the derivative vanishes at boundary point `1`, so `f₀` and the conclusion fail.
  - `hV`: **checked** — on `[0,1]`, take `V₀={1/2}`, `V₁={0,1}`, and `f₀=4(x-1/2)²`. This is a triad function for those ends and the boundary derivatives are nonzero. Add `b/4` to form `f`, where `b` is smooth, supported in `(1/4,3/4)`, and positive at `1/2`. Then `f` is smooth, agrees with `f₀` near the boundary, and has strict interior values, but has no zero fibre, so the conclusion fails; only the boundary-containment premise fails.
  - `hfs`: **checked** — let `f₀=x` and let `f=x` except `f(1/2)=1/4`. All other premises hold; smoothness and the conclusion fail.
  - `heq`: **checked** — let `f₀=x` and `f=1/2`. Boundary containment, smoothness, and strict interior values hold, but the boundary fibres fail and the functions do not agree near the boundary.
  - `hgval`: **checked** — let `f₀=x`, and subtract from `x` a smooth bump supported in `(1/4,3/4)` normalized to value `1/2` at `1/2`. All other premises hold; `f(1/2)=0` adds an interior zero, so both strict interior values and the conclusion fail.
- The two private fibre lemmas: **checked** — for the zero-fibre lemma, dropping `hV`, use `V₀={0}`, `V₁=∅`, `χ=0`, and a genuine boundary defining `ρ`; at the omitted boundary point the interpolation vanishes but membership fails. For the one-fibre lemma, instead use `V₀=∅`, `V₁={0}`, `χ=1`; at the other omitted boundary point the interpolation is one but membership fails. Dropping `hρ` in the zero-fibre lemma, use `ρ=0` and a function `χ` with `χ0=0`, `χ1=1`, and `χ(1/2)=0`; the zero statement is true at `1/2` while `1/2∉V₀`. For the one-fibre lemma, instead take `χ(1/2)=1` with the same endpoint values; the one statement is true at `1/2` while `1/2∉V₁`. No smoothness of `χ` is a premise of these two fibre lemmas. Dropping pointwise `hχ`, use `ρx=log 3`, `χx=2` for zero or `χx=-1` for one; endpoint conditions can be retained and the scalar identities above falsify the equivalence. Dropping `hχ₀` or `hχ₁`, evaluate at the corresponding end with the wrong endpoint value (`1` where `0` is required or `0` where `1` is required), keeping the other endpoint condition; the relevant fibre equivalence fails.
- `isTriadFunction_triadInterpolation`: **checked** — `hV` has the omitted-boundary counterexample above. `hρ` is refuted by `ρ=0` with a smooth cutoff that is `0` on `[0,1/4]` and `1` on `[3/4,1]`: its zero fibre is not just `V₀`. Dropping `hχ₀` (respectively `hχ₁`) and using the locally constant wrong value at that end makes the zero (respectively one) fibre wrong while the other premises hold. Dropping global `hχr`, use `ρx=log 3` and `χx=3` at an interior point: the interpolation is `-1/3`, outside `[0,1]`; endpoint neighbourhoods can remain unchanged. Dropping smooth `hχ` with a jump only in the interior leaves every other premise intact and makes the interpolation nonsmooth.
- `eventuallyEq_of_tsupport_sub_subset_compl`: **checked** — dropping `h`, take `f=1`, `g=0`, `s={x}`; the support is not in `sᶜ` and the functions differ near `x`. Dropping `hx`, take `s=∅` with the same functions; the support inclusion holds vacuously and the conclusion still differs near `x`. `TopologicalSpace Y` and `AddGroup M` are needed to state support/neighbourhoods and subtraction respectively.

### Q3 existential helpers and public existence declarations

- `exists_extended_of_approximation`: **declined** for removal of `hV`, `hf`, `hU`, `hbU`, `hclU`, `hC`, `hcover`, `hgc`, `hgs`, `hgK`, and `hgval`. This is an existential transport helper: deleting an input does not yield a fixed counterexample because an unrelated witness could satisfy the existential conclusion. Each premise is retained as the exact input to the existing relative-approximation construction, not advertised as an independent necessity theorem. `[CompactSpace M]` is explicitly omitted; the remaining model/manifold classes are needed to state the approximation types and interior predicates.
- Public `IsClosed.exists_isTriadFunction`: `hV₀` and `hV₁` are **checked** — in boundary coordinates on a nonempty Euclidean boundary, take one end to be `B\{p}` and the other `{p}`. They are disjoint and their union is the boundary, but the first is not closed; no continuous zero fibre can equal it. Swap the ends for the other closure premise. `hd` is **checked** — equal nonempty ends satisfy closedness and the boundary union but would require `0=1` at a point. `hV` is **declined** for generalization to arbitrary closed disjoint ends: arbitrary end sets can admit triad functions, so no universal counterexample is claimed; the statement remains the roadmap’s boundary-partition theorem. `IsManifold`, `T2Space`, and `SigmaCompactSpace` are **declined** as broader-topology generalizations, since the proof uses the manifold/normal cutoff construction and no counterexample is asserted. Charted-space/model classes are needed to state the conclusion.
- Public `IsTriadFunction.exists_isTriadFunction_isMorseOn_interior` and the private approximation hypotheses `hV`, `hf`, compactness/manifold/separation classes: **declined** for existential generalization for the same independent-witness reason; these are the exact premises of the established perturbation theorem and no broader existence result is claimed.
- Public `IsClosed.exists_isTriadFunction_isExcellent` inherits the checked closure/disjointness cases above and the explicitly declined boundary-partition and broader-topology generalizations. Its statement was not weakened during the docstring repair.

## Validation status and logs

The following are **not yet complete** and are not claimed to pass: final warning-fatal builds of every changed module, all source replays, ordinary-import public consumer, negative accessibility consumer, standard-only `#print axioms`, native LocalAxioms, focused module-system, and exact-base scoped lint.

Reason: after the initial build, `df -Pk` reported approximately `14,520,xxx` KiB free, below the mandatory `15 * 1024 * 1024 = 15,728,640` KiB threshold. No further Lean command was run and nothing was cleaned. The first build did compile `TauCeti.Algebra.Order.Ring.Basic` successfully with `PartialOrder`; it then reached `Boundary.Interior` and reported chart-basepoint/eventual-equality direction errors. Those errors were corrected before the commits, but the corrected module has not yet been rebuilt.

Scratch inputs and logs are under `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/sub-morse-triad-r3/`:

- `build-boundary-interior-wfail.log` — initial warning-fatal build and exact failure.
- `replay-boundary-interior.log` — initial replay before any Tau Ceti olean existed; unknown module prefix.
- `duplicate-search.log` — exact-base and open-PR duplicate searches.
- `character-spans-preflight.log` — successful character/span audit.
- `PublicApi.lean` — ordinary-import public API consumer, ready to run.
- `StandardAxioms.lean` — standard-only axiom print consumer, ready to run.
- `NegativePrivate.lean` — old/private/deleted name accessibility consumer, ready to run as an expected-failure check.
- `modules.txt` — seven-module scope for native LocalAxioms and focused module-system.
