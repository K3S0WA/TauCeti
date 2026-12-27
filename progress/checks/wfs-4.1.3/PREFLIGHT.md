# WFS §4.1.3 preflight — accessible right lifting through a strict pullback

## Target and ownership

Prove the dual of §4.1.2: for an accessible weak factorization system `(L, R)` on `M` and a right
adjoint `U : C ⥤ M` between locally presentable categories, the strict pullback of
`Clov(R) ⥤ Arrow M` along `Arrow C ⥤ Arrow M` is locally presentable, and its projection to
`Arrow C` is a right adjoint isofibration whose strict image is `R.inverseImage U`.
This is GKR Lemma 2.14 (2), not §4.1.2 and not the later factorization/lifting theorem.

Intention TauCetiRoadmap#7256 remains open, assigned to `K3S0WA`, and explicitly lists WFS §4.1.3
as next/in progress. Fresh open-PR searches for `ClovR` and `RightLiftedAccessible` returned zero
on 2026-12-27. Current upstream main `d89d081dfa4866acdec50b435b954df4ebe3b944` has no
`RightLiftedAccessible.lean` or competing declaration. Its only nearby change since the preceding
base is an unrelated one-line `MorphismProperty/Composition.lean` change.

## Exact integrated base

* Worktree: `verify-cat-presentability`.
* Branch: `integrated/mc-cat-model`.
* Exact base: `317e48a258d0465b14d18051e8204352441fd701`.
* Parents: accepted WFS §4.1.2 `db4b56294660d5b66d82922a2cf3b014b7eb78f3` and upstream main
  `d89d081dfa4866acdec50b435b954df4ebe3b944`.
* The upstream merge was clean; no accepted source conflict and no toolchain/Mathlib pin change.
* Exact-base prerequisite build of `ClovenRightAccessible`, `Categorical.Strict`,
  `Categorical.AccessibleLimits`, `Presentable.AccessibleLimits` and `AdjointFunctorTheorems`:
  **3,126 jobs, PASS**.

The base contains accepted WFS §3.3.2 and §4.1.2, AL §3.2.2 and §6.1.1, and upstream AL §7.1.1,
§7.1.2 and §7.1.3. In particular `IsAccessibleCategory.hasColimitsOfSize` and
`hasLimitsOfSize_iff_hasColimitsOfSize` come from upstream #69366 (`5a7eaf460a3c…`), so no old
unmerged accessibility-completeness branch is needed or permitted.

Do not edit accepted AL, WFS §4.1.2, Cat, pseudo-generating Smith or strict/categorical-pullback
sources. Prefer one new `TauCeti/CategoryTheory/MorphismProperty/RightLiftedAccessible.lean`.
The successful private colimit construction in `LeftLiftedAccessible.lean` may be read as an
analogy, but its private names cannot be imported; implement the dual cone argument directly.

## Statement and required route

For `h : IsAccessibleWFS.{w} L R`, `[IsLocallyPresentable.{w} C]` and `[U.IsRightAdjoint]`,
install `h.isLocallyPresentable`, `h.isWeakFactorizationSystem` and
`h.functorialFactorizationData_Z_isAccessible` locally. Use the actual

`StrictCategoricalPullback U.mapArrow (ClovR.forget h.functorialFactorizationData)`

and its first projection. Do not replace this with a categorical pullback in the conclusion.

1. Obtain `U.IsAccessible` from `Functor.isAccessible_of_isRightAdjoint`. Prove `U.mapArrow`
   accessible by choosing a common regular cardinal for the source category and `U`, then the
   pointwise arrow-colimit argument. Do **not** assume the right adjoint preserves colimits.
2. Obtain `ClovR.forget.IsAccessible` from its right-adjoint instance. Transfer accessibility to
   the strict pullback with `StrictCategoricalPullback.categoricalPullbackEquivalence` and
   `CategoricalPullbackAccessible.isAccessibleCategory_categoricalPullback`.
3. Prove the dual strict-pullback limit-creation helper: the first leg preserves limits, the
   second leg creates limits and is an isofibration. Use the induced cone, limit creation and
   isofibrant strictification, then componentwise `desc`/`fac`/`uniq` (or their limit equivalents)
   and reflection. `U` preserves limits by its right-adjoint instance; prove `U.mapArrow`
   preserves limits pointwise using `Comma.fstSndJointlyReflectLimit`. This gives limits of the
   strict pullback and preservation by `π₁`.
4. Apply `IsAccessibleCategory.hasColimitsOfSize` to the accessible, complete strict pullback.
   Accessibility plus these colimits gives local presentability.
5. For the right-adjoint projection, transfer `CategoricalPullbackAccessible.π₁_isAccessible`
   across `toCategoricalPullback_comp_π₁`, then use
   `Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits`. Do not try to infer accessibility
   from limit preservation. `StrictCategoricalPullback.isIsofibration_π₁` gives isofibration.
6. Prove the strict image equals `(R.inverseImage U).objectPropertyArrow` using the strict object
   equality and `ClovR.image_eq` or `ClovR.right_iff_exists_forget_obj_eq` in both directions.
   Keep the equality orientation exact; do not substitute essential image.

Expose a complete conjunction or named component theorems covering all four conclusions. Include a
named `Type 0` identity-adjunction instantiation using `isAccessibleWFS_isomorphisms_top`. Since
its right class is `⊤`, give an exact strict-image membership equivalence to `True` and a concrete
`Bool` arrow witness. No anonymous library example. An ordinary-import consumer outside `TauCeti/`
must exercise the general API and concrete results.

## Gate and constraints

Require exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint against `317e48a258d0465b14d18051e8204352441fd701`,
native LocalAxioms, ordinary-import consumers and principal standard-only axiom reports, actual
long lines and declaration spans at most 50, and Q1–Q5 with theorem-by-theorem Q3. Additions <3000,
new files <1250 lines. No `sorry`, new axiom, `native_decide`, `set_option`, library
Consumer/Checks/Examples file or anonymous example. Search exact new names on current upstream,
pinned Mathlib and open PRs before the final quality report. Informational dot-notation baseline
ratcheting is not a new finding; record it separately and never edit the baseline to silence it.

Use the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete sources, refs, packages,
build outputs, worktrees or scratch directories. Coordinator builds are paused while the member
works. No full verifier, external CI, push, PR, issue, comment, Reedy work, cell-complex work,
collar/gluing work, MC §4.1.3 or other target. Record exact head/files/checks/gaps and do not claim
success with an unrun gate.
