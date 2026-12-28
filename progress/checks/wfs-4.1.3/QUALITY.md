# WFS §4.1.3: proof and verification report

## Exact committed result

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cat-presentability`
- Branch: `integrated/mc-cat-model`
- Head: `fb3be1611f5f317993bedb98549f4f4ad424944b`
- Parent / required exact base: `317e48a258d0465b14d18051e8204352441fd701`
- Worktree status: clean (zero porcelain entries)
- Only committed file: `TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean`, 445 lines
- Module SHA-256: `8d71911b1f9b016b3b2d1b14784c68877bf2d634cfd2e1f473ce9b8925f19961`
- External ordinary-import consumer: `.ultramath/smy6gkf4d/m1/Consumer.lean`, 81 lines
- Consumer SHA-256: `d5299b8635e96006565d3d4d30815b090df8d68ef9cdbd0c42b5752b8a387b39`

The proof uses the actual `TauCeti.StrictCategoricalPullback` of `U.mapArrow` and `ClovR.forget`.
It proves local presentability, the right-adjoint and isofibration conclusions for `π₁`, and the
strict-image equality with `(R.inverseImage U).objectPropertyArrow`. The `Type 0` package uses
`𝟭 (Type 0)` and `isAccessibleWFS_isomorphisms_top`; the exact membership theorem identifies the
strict image with `True`, and the identity-on-`Bool` arrow is a compiled witness.

## Mathematical route

A private generic construction proves that `π₁` creates small limits when the first leg preserves
limits and the second leg creates limits and is an isofibration. The induced cone is limiting by
preservation and the diagram equality isomorphism. Creation lifts it through the second leg, and
the isofibration strictifies the lifted point. Componentwise `lift`, `fac`, and `uniq` prove the
universal property; reflection uses the same cone isomorphism and reflection by the second leg.

`U` is accessible by `Functor.isAccessible_of_isRightAdjoint`. A common regular cardinal from
`IsCardinalAccessibleCategory.uniformization` makes `U.mapArrow` accessible by pointwise filtered
colimits. No colimit preservation for `U` is assumed. Its right-adjoint limit preservation gives
pointwise limit preservation by an explicit comma limit cone and `Comma.fstSndJointlyReflectLimit`.
Accessibility transfers from the categorical pullback through the strict/categorical equivalence.
The complete accessible strict pullback has small colimits by
`IsAccessibleCategory.hasColimitsOfSize`, giving local presentability. Accessibility of the
categorical-pullback projection transfers through `toCategoricalPullback_comp_π₁`; the accessible
right-adjoint theorem then applies. The strict-image proof uses literal object equality and
`ClovR.right_iff_exists_forget_obj_eq` in both directions, never essential image.

## Gate run on the exact clean committed head

- `lake build --wfail TauCeti.CategoryTheory.MorphismProperty.RightLiftedAccessible`: PASS,
  3,128 jobs.
- Direct source replay with `-DwarningAsError=true`: PASS, no output.
- Exact-base scoped lint against `317e48a258d0465b14d18051e8204352441fd701`, with the
  incompatible ambient `LEAN_PATH` unset: PASS. Source/import/header checks and all 13 environment
  linters pass; 72 declarations checked and zero new dot-notation findings. The informational
  report lists 1,111 ratchetable and stale baseline entries; no baseline was edited. An initial
  attempt that inherited Lean 4.33 library paths failed before candidate diagnostics; the corrected
  Lean 4.38-environment run above is the completed gate.
- Native LocalAxioms: PASS, 72 compiled declarations, zero violations.
- Focused module-system check: PASS, the one changed module opts into the module system.
- Ordinary-import external consumer with `-DwarningAsError=true`: PASS. It applies the general
  package and consumes the `Type 0` package, exact membership equivalence, and `Bool` witness.
  All 12 principal and consumer axiom reports contain only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Actual TauCetiTools `long_lines.py` on module and consumer: PASS. `git diff --check`: PASS.
- Explicit declaration-span check: 29 module declarations, maximum span 45 lines; four consumer
  declarations, maximum span 21 lines.
- Forbidden-construct scan: no `sorry`, new axiom, `native_decide`, `set_option`, library consumer,
  anonymous example, or checks/examples module. No accepted source was edited.
- Final disk reading: 18 GiB available. No source, ref, package, build output, worktree, or scratch
  directory was deleted. No full verifier, external CI, push, PR, issue, or comment was used.

## Quality pass

- Q1 Mathlib duplicates: **checked**. Searched pinned Mathlib for every new public declaration
  name; no matches. Reused `ClovenRightAccessible`, `StrictCategoricalPullback`,
  `CategoricalPullbackAccessible`, and `AdjointFunctorTheorems` rather than duplicating them.
- Q2 Tau Ceti duplicates on main and in open PRs: **checked**. Searches on upstream
  `d89d081dfa4866acdec50b435b954df4ebe3b944` found none. Read-only GitHub open-PR searches for
  `RightLiftedAccessible` and `clovR_rightLifted` on 2026-12-28 each returned
  `total_count = 0`, `incomplete_results = false`.
- Q3 Hypotheses: **declined** for minimality counterexamples, with the theorem-by-theorem audit
  below. No extra hidden hypotheses or instance premises remain; two components explicitly omit
  the locally-presentable-source and right-adjoint premises they do not use.
- Q4 Section variables: **checked**. The committed module build, warning-fatal replay, and scoped
  unused-section-variable/environment linters pass without warnings. `image_clovR_rightLifted_π₁`
  and `isIsofibration_clovR_rightLifted_π₁` have explicit `omit` clauses for unused instances.
- Q5 Proofs of at most 50 lines: **checked**. All 29 module declarations are at most 45 lines; the
  largest is `isAccessible_clovR_rightLifted_π₁`.

### Theorem-by-theorem Q3

- `image_clovR_rightLifted_π₁`: **declined**. Its proof uses only the WFS projection of `h`; the WFS
  is essential to identifying the cloven strict image with `R`, while accessibility is retained to
  match the target API. No minimality claim is made for the accessibility packaging.
- `isLocallyPresentable_clovR_rightLifted`: **declined**. The construction uses local presentability
  of `M` and accessible `h.functorialFactorizationData.Z` (both supplied by `h`), local
  presentability of `C`, accessibility supplied by `U.IsRightAdjoint`, and limit preservation by
  `U.mapArrow`. These are the roadmap hypotheses; alternative weaker presentations and
  countermodels were not investigated.
- `isRightAdjoint_clovR_rightLifted_π₁`: **declined**. It uses local presentability of the strict
  pullback and `C`, creation of small limits by `π₁`, accessibility transferred from the
  categorical-pullback projection, and preservation by `U.mapArrow` following from
  `U.IsRightAdjoint`. No counterexample/minimality assertion is made for special `U`.
- `isIsofibration_clovR_rightLifted_π₁`: **declined**. Only `ClovR.forget_isIsofibration` and the
  general strict-pullback instance are used. Accessibility and adjunction are explicitly omitted;
  `h` still determines the particular strict pullback in this uniform component API.
- `clovR_rightLifted_package`: **declined**. It has exactly the roadmap premises and combines the
  preceding results; no additional minimality premise is introduced.
- `clovR_rightLifted_type_zero_package`: **n/a**. Closed instantiation, no variable hypotheses.
- `clovR_rightLifted_type_zero_mem_image_iff`: **n/a**. It quantifies over an arbitrary arrow and
  adds no premises.
- `clovR_rightLifted_type_zero_id_mem_image`: **n/a**. Closed concrete witness, no premises.
- Private construction helpers: **declined**. Their preservation, creation, and isofibration
  premises are exactly what the strict-pullback limit construction consumes. `HasLimitsOfSize C`
  supplies the explicit comma limit cones; `PreservesLimitsOfSize U` supplies preservation of their
  images. The uniform-cardinal hypotheses are exactly what pointwise arrow accessibility consumes.
  No unused premise was detected by the linter.

## Gaps

None in the requested proof or gate. A full verifier and external CI were intentionally not run, as
required. The preflight was read from the programme checkout at
`repo/progress/checks/wfs-4.1.3/PREFLIGHT.md` (programme commit `06524ab0d92`), since it is not
tracked at the integrated base.
