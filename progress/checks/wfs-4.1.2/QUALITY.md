# WFS §4.1.2: proof and verification report

## Exact committed result

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cat-presentability`
- Branch: `integrated/mc-cat-model`
- Head: `db4b56294660d5b66d82922a2cf3b014b7eb78f3`
- Parent / required exact base: `247190b03c31ef33412ab71252c9de30ed0b8ce6`
- Worktree status: clean (zero porcelain entries)
- Only committed file: `TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean`, 391 lines
- Module SHA-256: `a40052375f3d558c6b7c00aed643ae6b48fadaff0a9899af6876829f89e36b0b`
- External consumer: `.ultramath/smy6caxig/m1/LeftLiftedAccessibleConsumer.lean`, 66 lines
- Consumer SHA-256: `7cb07fe043ac02964bcab00360b340040e23ab067ae016d6a19fc8440a9757f3`

The proof uses the actual `TauCeti.StrictCategoricalPullback` of `V.mapArrow` and `ClovL.forget`.
It proves local presentability, the left-adjoint and isofibration conclusions for `π₁`, and the
strict-image equality with `(L.inverseImage V).objectPropertyArrow`. The `Type 0` package uses
`𝟭 (Type 0)` and `isAccessibleWFS_isomorphisms_top`; the exact membership theorem identifies the
strict image with `IsIso f.hom`, and the identity-on-`Bool` arrow is a compiled witness.

## Gate run on the exact clean committed head

- `lake build TauCeti.CategoryTheory.MorphismProperty.LeftLiftedAccessible --wfail`: PASS,
  3,116 jobs.
- `lake env lean -DwarningAsError=true TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean`:
  PASS, no output.
- `bash scripts/local-checks.sh axioms --base 247190b03c31ef33412ab71252c9de30ed0b8ce6`:
  PASS, 70 compiled declarations, zero violations.
- `bash scripts/local-checks.sh lint --base 247190b03c31ef33412ab71252c9de30ed0b8ce6`
  with the incompatible ambient `LEAN_PATH` unset: PASS. Source checks, import checks, header
  style, and all 13 environment linters pass; 70 declarations checked and zero new dot-notation
  findings. The driver also prints an informational baseline-ratcheting message; no baseline was
  edited.
- Ordinary-import external consumer with `-DwarningAsError=true`: PASS. It applies the general
  package and image API and consumes the `Type 0` package, membership equivalence, and identity
  witness. All six axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Actual TauCetiTools `long_lines.py` on module and consumer: PASS. `git diff --check`: PASS.
- Explicit declaration-span check: 26 declarations, maximum span 46 lines (`declaration-spans.log`).
- Forbidden-construct scan: no `sorry`, new axiom, `native_decide`, `set_option`, library consumer,
  anonymous example, or checks/examples module. No accepted source was edited.
- Final disk reading: 18 GiB available. No source, ref, package, build output, worktree, or scratch
  directory was deleted. No full verifier, external CI, push, PR, issue, or comment was used.

## Quality pass

- Q1 Mathlib duplicates: **checked**. Searched pinned Mathlib for `LeftLiftedAccessible`,
  `clovL_leftLifted`, `isLocallyPresentable_clovL_leftLifted`, and `image_clovL_leftLifted`; no
  matches. Reused `ClovenLeftAccessible`, `StrictCategoricalPullback`,
  `CategoricalPullbackAccessible`, and `AdjointFunctorTheorems` rather than duplicating them.
- Q2 Tau Ceti duplicates on main and in open PRs: **checked**. Exact-base and recorded-upstream
  searches found none. GitHub open-PR searches for `LeftLiftedAccessible` and
  `clovL_leftLifted_package` each returned zero results. The GitHub commits API confirmed upstream
  main `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`.
- Q3 Hypotheses: **declined** for minimality counterexamples, with the theorem-by-theorem audit
  below. No extra hidden hypotheses or instance premises remain; two components explicitly omit
  the locally-presentable-source and left-adjoint premises they do not use.
- Q4 Section variables: **checked**. The committed module build, warning-fatal replay, and scoped
  unused-section-variable/environment linters pass without warnings. `image_clovL_leftLifted_π₁`
  and `isIsofibration_clovL_leftLifted_π₁` have explicit `omit` clauses for unused instances.
- Q5 Proofs of at most 50 lines: **checked**. All 26 declarations are at most 46 lines; the largest
  is `isLocallyPresentable_clovL_leftLifted`.

### Theorem-by-theorem Q3

- `image_clovL_leftLifted_π₁`: **declined**. Its proof uses only the WFS projection of `h`; the WFS
  is essential to identifying the cloven strict image with `L`, while accessibility is retained to
  match the target API. No minimality claim is made for the accessibility packaging.
- `isLocallyPresentable_clovL_leftLifted`: **declined**. The construction uses local presentability
  of `M` and accessible `h.functorialFactorizationData.Z` (both supplied by `h`), local
  presentability of `K`, and colimit preservation supplied by `V.IsLeftAdjoint`. These are the
  roadmap hypotheses; alternative weaker presentations and countermodels were not investigated.
- `isLeftAdjoint_clovL_leftLifted_π₁`: **declined**. It uses local presentability of the strict
  pullback and `K`, creation of small colimits by `π₁`, and preservation by `V.mapArrow` following
  from `V.IsLeftAdjoint`. No counterexample/minimality assertion is made for special `V`.
- `isIsofibration_clovL_leftLifted_π₁`: **declined**. Only `ClovL.forget_isIsofibration` and the
  general strict-pullback instance are used. Accessibility and adjunction are explicitly omitted;
  `h` still determines the particular strict pullback in this uniform component API.
- `clovL_leftLifted_package`: **declined**. It has exactly the roadmap premises and combines the
  preceding results; no additional minimality premise is introduced.
- `clovL_leftLifted_type_zero_package`: **n/a**. Closed instantiation, no variable hypotheses.
- `clovL_leftLifted_type_zero_mem_image_iff`: **n/a**. It quantifies over an arbitrary arrow and
  adds no premises.
- `clovL_leftLifted_type_zero_id_mem_image`: **n/a**. Closed concrete witness, no premises.
- Private construction helpers: **declined**. Their preservation, creation, and isofibration
  premises are exactly what the strict-pullback colimit construction consumes. `HasColimitsOfSize K`
  supplies the arrow-evaluation instances; `PreservesColimitsOfSize V` supplies preservation of the
  resulting cocones. No unused premise was detected by the linter.

## Gaps

None in the requested proof or gate. A full verifier and external CI were intentionally not run, as
required. The preflight file was read from programme commit `edbbcebd534`, since it is not tracked
at the integrated base.
