# WFS §4.1.2 preflight — accessible left lifting through a strict pullback

## Target and ownership

Prove: for an accessible weak factorization system `(L, R)` on `M` and a left adjoint
`V : K ⥤ M` between locally presentable categories, the strict pullback of
`Clov(L) ⥤ Arrow M` along `Arrow K ⥤ Arrow M` is locally presentable, and its projection to
`Arrow K` is a left adjoint isofibration whose strict image is `L.inverseImage V`.
This is GKR (2.13) and Lemma 2.14 (1), not the dual §4.1.3 and not the later factorization theorem.

Intention TauCetiRoadmap#7256 remains open, assigned to `K3S0WA`, and explicitly lists WFS §4.1.2
as next/in progress. A fresh public search on 2026-12-27 found open TauCeti#70403 for the §4.1.1
`leftLifted` lifting-class identities; it is not a competing §4.1.2 strict-pullback implementation.
Searches for open `ClovL` PRs and open accessible strict-pullback PRs returned zero. Recorded
upstream main `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212` has no implementation or proposed
`clovL_leftLifted_package`/`LeftLiftedAccessible` declaration.

## Exact integrated base

* Worktree: `verify-cat-presentability`.
* Branch: `integrated/mc-cat-model`.
* Exact base: `247190b03c31ef33412ab71252c9de30ed0b8ce6` (accepted AL §6.2.2).
* Upstream main rechecked by `git ls-remote`: `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`.
* Exact-base prerequisite build of `ClovenLeftAccessible`, `Categorical.Strict`,
  `Categorical.AccessibleLimits` and `AdjointFunctorTheorems`: **3,114 jobs, PASS**.
* Accepted WFS §3.3.2 `0737f86e39159ab791cc638a4daa4beb23d77980`, AL §3.2.2
  `5c005618f7316a2c7386a3b654613db259a6def4` and AL §6.1.1 are ancestors of this base.

Do not edit the accepted AL §6.2.2, Cat, pseudo-generating Smith or strict/categorical-pullback
sources. Prefer one new canonical module such as
`TauCeti/CategoryTheory/MorphismProperty/LeftLiftedAccessible.lean`.

## Statement and suggested construction

For `h : IsAccessibleWFS.{w} L R`, `[IsLocallyPresentable.{w} K]` and
`[V.IsLeftAdjoint]`, install `h.isLocallyPresentable`, `h.isWeakFactorizationSystem` and
`h.functorialFactorizationData_Z_isAccessible` locally. Use the actual strict pullback

`StrictCategoricalPullback V.mapArrow (ClovL.forget h.functorialFactorizationData)`

and its first projection. Do not replace it with a categorical pullback in the public conclusion.

The available route is:

1. `V` preserves small colimits by its left-adjoint instance. Prove the needed `mapArrow`
   filtered-colimit preservation/accessibility locally (the similar helper in
   `MorphismProperty/Accessible/Comma.lean` is private and cannot be imported).
2. `ClovL.forget` creates small colimits, is accessible and is an isofibration. Use
   `StrictCategoricalPullback.categoricalPullbackEquivalence` and the accepted
   `CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback` to transfer
   accessibility to the strict pullback.
3. Construct strict-pullback colimits from colimits in the base, using creation by
   `ClovL.forget` and preservation by `V.mapArrow`. This supplies local presentability and
   preservation by the first projection; the locally presentable left-adjoint functor theorem
   then supplies `IsLeftAdjoint`. `StrictCategoricalPullback.isIsofibration_π₁` supplies the
   isofibration conclusion.
4. Prove the strict image is exactly `(L.inverseImage V).objectPropertyArrow` using
   `ClovL.mem_image_iff`/`ClovL.image_forget` and the equality field of each strict-pullback
   object. Keep equality orientations and `Arrow.mk` coercions explicit. Do not confuse strict
   image with essential image.

Expose a complete conjunction or equivalently named component theorems covering all four
conclusions. Include a named `Type 0` identity-adjunction instantiation using
`isAccessibleWFS_isomorphisms_top`, with an exact image/membership check; no anonymous library
example. An ordinary-import consumer outside `TauCeti/` must exercise the general API and the
concrete instantiation.

## Gate and constraints

Require exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint against the base above, native LocalAxioms,
ordinary-import consumers and principal standard-only axiom reports, actual long lines and
declaration spans at most 50, and Q1–Q5 with theorem-by-theorem Q3. Additions <3000, new files
<1250 lines. No `sorry`, new axiom, `native_decide`, `set_option`, library Consumer/Checks/Examples
file or anonymous example. Search exact new names on current upstream, pinned Mathlib and open
PRs before the final quality report.

Use the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete sources, refs, packages,
build outputs, worktrees or scratch directories. Coordinator builds are paused while the member
works. No full verifier, external CI, push, PR, issue, comment, Reedy work, cell-complex work,
collar/gluing work, WFS §4.1.3, MC §4.1.3 or other target. Record exact head/files/checks/gaps and
do not claim success with an unrun gate.
