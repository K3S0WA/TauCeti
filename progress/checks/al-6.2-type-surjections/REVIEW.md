# Surjections check — final report

## Result and exact revision

Proved the AccessibleLimits §6.2 surjections prerequisite, without starting the bijections check or ModelCategories §4.1.3.

- Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cat-presentability`
- Branch: `integrated/mc-cat-model`
- Base: `fb3be1611f5f317993bedb98549f4f4ad424944b`
- Committed head: `8785d191edf4f08a0013d490afe57efb4d49d1f5`
- Tree: `9041e15674ab340e2f763f6b2eca8127bd5358b8`
- Only changed source: `TauCeti/CategoryTheory/Presentable/TypeSurjections.lean`, +268/-0
- Source SHA-256: `95d4ea75188d6ab5ba1cb2ebabeb8e5cce3720efc2f3642e476cb84af968821f`
- Worktree is clean, the head source equals the checked file, and no accepted AL/WFS/Cat/Smith source or baseline was edited.

## Construction

`ObjectProperty.typeSurjections` is literally `fun f ↦ Function.Surjective f.hom`, with public `_iff` API. The file proves the exact split-epi equivalence using `isSplitEpi_iff_surjective`, repleteness, accessibility of the exact `FullSubcategory`, and existential regular-cardinal filtered-colimit closure at `aleph0`. It includes the required `Bool ⟶ PUnit` positive and `PUnit ⟶ Bool` negative witnesses.

Surjectivity is identified with RLP against the singleton empty-to-`PUnit` arrow. Filtered closure is proved by factoring every lifting square through a filtered stage using finite presentability and `IsCardinalPresentable.exists_commSq_of_isColimit`, lifting there, and composing with the cocone leg. Accessibility uses `rlp_closedPresentation`: the canonical presentable-arrow presentation is refined so every stage is again RLP and presentable. Direct finite-generator hom bounds prove every lifting-square smallness obligation. The resulting presentable-surjection stages give `HasSmallFilteredGenerator`, to which the existing accessibility theorem applies. This is not an inference from split-epi algebras or a strict-image solution-set theorem, and the full subcategory retains all arrow morphisms.

## Exact-head checks

All requested local checks passed at the committed clean head:

- Changed-module `lake build --wfail TauCeti.CategoryTheory.Presentable.TypeSurjections`: **PASS**, 2,816 jobs.
- Exact-source `lake env lean -DwarningAsError=true` replay: **PASS**, zero diagnostics.
- Scoped `lake lint -- --base fb3be1611f5f317993bedb98549f4f4ad424944b`: **PASS**, one changed module, 23 declarations, no new finding; informational grandfathering/baseline data was not edited.
- Native LocalAxioms: **PASS**, 23 compiled declarations, zero violations.
- Ordinary-import consumer: **PASS** for exact predicate, split-epi equivalence, repleteness, accessibility, existential closure, and both witnesses. All 16 public-declaration `#print axioms` reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Actual long-line checker: **PASS** for source and consumer. Declaration spans: **PASS**, maximum 32 lines over 22 source declarations.
- Source guards and `git diff --check`: **PASS**. No `sorry`, new axiom, `native_decide`, `set_option`, anonymous example, or library Consumer/Checks/Examples file.
- Q1–Q5 including declaration-by-declaration Q3: recorded in `QUALITY.md`. Upstream and pinned-Mathlib duplicate searches found none; all three read-only open-PR name searches returned zero.

Logs and the consumer are in the worktree's `.scratch/al-6.2-type-surjections/`; the consumer hash is `d5f1b7b38987aa997ff0a975d8e8df812d1c4608883ef337232642fabccb51a8`.

## Gaps and scope

No gap remains in the requested theorem or required local gate. Private-helper Q3 minimality questions that were not proved are explicitly marked `declined` in `QUALITY.md`; they do not weaken any target conclusion. No full verifier or external CI was run, as instructed. No push, PR, issue, comment, baseline update, bijections proof, or MC §4.1.3 work was performed.

## Coordinator independent acceptance — 2026-12-28

The coordinator checked the literal statement and the full RLP/filtered-generation argument, then
reran the exact clean-head gate. The RLP characterization is correct in both directions: lifts pick
preimages, while a right inverse constructs the required lift. Filtered lifting squares factor
through a stage by finite presentability, so closure follows by lifting there and composing with the
cocone leg. The lifting-square smallness bound uses finite generator hom-types and presentability of
`X`. `rlp_closedPresentation` then produces surjective presentable stages with all required bounds,
giving a genuine small filtered generator for the exact full subcategory. This is not an inference
from split-epi algebras or an unproved strict-image theorem.

Independent results: **2,816-job build**, both warning-fatal replays, **16 standard-only reports**,
native LocalAxioms **23/0**, scoped lint **23 declarations/zero new findings**, long lines clean,
source spans 22/max 32 and consumer spans 7/max 23. Exact source/consumer hashes, +268/−0 scope and
final clean-head checks pass. Current upstream `4deea3d41f` has no matching declarations; exact
pinned-Mathlib and open-PR name searches found none. The `pemptyToPUnit` substring was inspected and
is unrelated. Logs are in `coordinator/`. Ultramath `smy6jkdzf` was accepted with `finish: true` and
ended solved. No full verifier, external CI, push, PR, issue or comment was performed.
