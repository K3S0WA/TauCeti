# Next-target eligibility after accepted WFS §5.1.4

## Decision

**Do not start WFS §5.2.2 yet.** Its local WFS §5.1.4 need is accepted, but AccessibleLimits
§5.1.3 and §6.1.1 are not available as the full roadmap theorems. AccessibleLimits §7.1.2, by
contrast, is now implemented on upstream `main`; the old blanket statement that all three
AccessibleLimits needs are missing is stale.

**Next ACTUALLY eligible Roadmap A target: AccessibleLimits §7.1.3.** Prove that an accessible
category is complete exactly when it is cocomplete. This is independent of the unfinished Layers
5–6. Its exact `Needs` line is satisfied by current Tau Ceti `main` and the currently pinned
Mathlib revision, and neither current source nor the live open-PR/Intention checks found an owner
for this exact target. It is therefore an implementation target, not an audit blocker and not an
already-proved theorem.

**The first B target to examine is GT1.2.01, and it is still open and eligible as a distinct
source-domain/radial-atlas wrapper.** Existing whole-space `ballExterior` infrastructure and the
newer two-disc complement do not state it. PR #55037 is continuous closed-ball isotopy work, not
this smooth wrapper. Intention #285 remains open with the live `administrative-hold` label, so do
not start the GT1.1 collar or full-boundary-gluing track and do not infer that every later
collar-producing GT1.2 row is released. GT1.2.01 only consumes already-existing Layer-1.1 API; it
does not construct the reserved general collar theorem or full-boundary gluing.

No source, PR, issue, comment, branch or accepted proof was changed in this audit.

## Fresh primary state and reproducibility

- At **2026-12-19T23:17:27Z**, a final `git fetch --filter=blob:none origin main` updated both
  member-local clone refs. After the target-relevant advance was inspected, checked-out `HEAD` and
  `origin/main` were confirmed equal at **2026-12-19T23:18:33Z**:
  - Tau Ceti: **`4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1`** (`2026-12-19T21:36:38Z`).
  - TauCetiRoadmap: **`954dba05fdea54166b58b628f16b8546b1668232`** (`2026-12-19T23:16:10Z`).
- These are fresh clones under this member's `.scratch/`, not the old `.scratch/TauCetiRoadmap`
  snapshot (`10e0092949e6`) or the root's stale `tauceti/main` ref (`414f5dd11b2b`).
- Current roadmap source:
  [WFS README at 954dba0](https://github.com/TauCetiProject/TauCetiRoadmap/blob/954dba05fdea54166b58b628f16b8546b1668232/TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md),
  [AccessibleLimits README at 954dba0](https://github.com/TauCetiProject/TauCetiRoadmap/blob/954dba05fdea54166b58b628f16b8546b1668232/TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md), and
  [GeometricTopology README at 954dba0](https://github.com/TauCetiProject/TauCetiRoadmap/blob/954dba05fdea54166b58b628f16b8546b1668232/TauCetiRoadmap/GeometricTopology/README.md).
- Live PR/issue evidence was retrieved from the public GitHub API between
  **2026-12-19T22:58:04Z**, with every target query and core PR/Intention object
  revalidated between **2026-12-19T23:18:39Z and 2026-12-19T23:21:36Z**. Exact request URLs and raw JSON are recorded in `.scratch/api/meta.json`
  and `.scratch/api/*.json`.
- Both current manifests pin Mathlib **`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`**.
  Declaration checks below use that exact local source revision.

A fast-moving upstream advance was explicitly inspected before fixing these refs. Compared with
the earlier same-hour Tau Ceti snapshot, the target-relevant source additions were only
`CategoryTheory/Inserter/Limits.lean` (a limit-closure theorem for invertible structure maps) and
collar `Local`/`Shrink` changes. There was no new §5.1.3/§6.1.1 result, §7.1.3 declaration, or
ball-exterior wrapper. The new roadmap snapshot changed neither the A statements/Needs nor
GeometricTopology §1.2. The final searches above were rerun after this advance, not inherited from
the older snapshot.

The accepted WFS record was checked separately:
`progress/accepted/wfs-5.1.4/COORDINATOR_REVIEW.md` calls it an accepted **local proof bundle**, not
a canonical file, PR-scoped receipt, PR, CI result or upstream approval. This audit makes no stronger
claim. `topStrictDoubleIso` is not present on upstream `main` at the pinned snapshot.

## 1. WFS §5.2.2: statement, exact needs and why it is not ready

At fresh WFS README lines 365–375 the statement is:

> Prove: a small category `J` with a functor to `Arrow C`, `C` locally presentable, generates an
> accessible algebraic weak factorization system whose algebras are the maps equipped with lifts
> against the objects of `J`, natural in the morphisms of `J`; for `J` discrete on a small set `I`,
> its underlying weak factorization system is `(I.rlp.llp, I.rlp)`.

Exact `Needs`: **§5.1.4; Part AccessibleLimits §5.1.3, §6.1.1, §7.1.2.**

| Need | Fresh finding |
|---|---|
| WFS §5.1.4 | Satisfied only by the accepted local original algebra/coalgebra recognition bundle. Do not replace it with an object-level GKR equivalence or call it upstream. |
| AL §5.1.3 | **Missing in full.** The statement requires the forgetful functors of all six endofunctor/(co)pointed/(co)monad algebra/coalgebra categories to be faithful conservative isofibrations and to create the stated (co)limits. Existing generic `Functor.IsIsofibration` code and scattered Mathlib (co)limit instances do not prove this conjunction. No current-main instance/theorem joins all six forgetful sides to the required isofibration/(co)limit API. The accepted local §5.1.2 definitions/equifier equivalences also do not supply §5.1.3. |
| AL §6.1.1 | **Missing.** No current-main implementation of `isAccessibleCategory_equifier`, `isAccessibleCategory_inserter`, `isAccessibleCategory_categoricalPullback`, or the six cardinal-free accessible (co)algebra category results was found. Existing `CategoricalPullback` equivalence/groupoid API is not its accessibility theorem. |
| AL §7.1.2 | **Available upstream now.** `TauCeti/CategoryTheory/Presentable/AdjointFunctorTheorems.lean` lines 68–80 implements the left-adjoint equivalence; lines 124–130 proves right adjoints between accessible categories are accessible; lines 133–141 gives the right-adjoint equivalence with a complete source. `LocallyPresentable.lean` lines 45–59 supplies completeness for locally presentable categories. Commit `70734bda7a7c46c5994bc97c6f5ef0da7158b521` introduced the adjoint results; `9201477a57a5387b96da37717b3d1720a4f201c2` introduced the completeness result. |

Source links:
[`AdjointFunctorTheorems.lean`](https://github.com/TauCetiProject/TauCeti/blob/4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1/TauCeti/CategoryTheory/Presentable/AdjointFunctorTheorems.lean),
[`LocallyPresentable.lean`](https://github.com/TauCetiProject/TauCeti/blob/4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1/TauCeti/CategoryTheory/Presentable/LocallyPresentable.lean),
and the distinct generic
[`Functor.IsIsofibration`](https://github.com/TauCetiProject/TauCeti/blob/4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1/TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean#L55-L61).
The mere presence of that class is not evidence that the §5.1.3 conjunction is proved.

The immediate WFS successors are not a way around the missing needs:

- **§5.2.3** needs §3.3.2 and §5.2.2.
- **§5.3.1** needs §5.1.4, §4.1.2 and §4.1.3; §4.1.2/3 still depend on the blocked §3.3.2 and
  AccessibleLimits infrastructure.
- **§5.3.2** needs §3.3.2, §5.1.4, §5.3.1 and §4.2.3.

The excluded WFS §2.1.* small-object/MC–Smith chain was not counted as available.

### Live ownership checks for the A lane

The public API found only **one open ModelCategoryTheory Intention**, the programme-owned
[#7256](https://github.com/TauCetiProject/TauCetiRoadmap/issues/7256), so it is not a competing
claim. PR searches returned zero for `AccessibleLimits`, `Garner`, `algebraic weak factorization`,
and `equifier`; the revalidated `inserter` search returned zero after #58753 landed upstream.
The earlier nine broad `adjoint functor` hits were unrelated to the AccessibleLimits targets. These are
bounded title/body/source searches, not a claim of mathematical nonexistence in every unindexed
location.

## 2. Exact next A target: AccessibleLimits §7.1.3

Fresh AccessibleLimits README lines 429–439 states:

> Prove: an accessible category is complete exactly when it is cocomplete. (AR, Cor. 2.47.)

Exact `Needs`: **§7.1.1; Mathlib `SolutionSetCondition.of_isCardinalAccessible`,
`isRightAdjoint_of_preservesLimits_of_solutionSetCondition`, `Presentable/Dense.lean`,
`Presentable/Presheaf.lean`, `hasColimits_of_reflective`.**

### Dependency check against current source

1. **§7.1.1 is on upstream `main`.** `LocallyPresentable.lean:55–59` is
   `instance hasLimitsOfSize_of_isLocallyPresentable [IsLocallyPresentable.{w} C] :
   HasLimitsOfSize.{w,w} C`. The same file's lines 45–51 also gives the more general cocomplete
   accessible result needed for the forward direction.
2. [`SolutionSetCondition.of_isCardinalAccessible`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean#L31-L36)
   exists with precisely the accessible-category/functor assumptions.
3. [`isRightAdjoint_of_preservesLimits_of_solutionSetCondition`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/CategoryTheory/Adjunction/AdjointFunctorTheorems.lean#L83-L89)
   exists with the complete-source, limit-preservation, solution-set and locally-small premises.
4. `Mathlib/CategoryTheory/Presentable/Dense.lean` and `Presheaf.lean` are present. Dense restricted
   Yoneda full/faithful instances are available in `Functor/KanExtension/DenseIff.lean:35–42`.
5. [`hasColimits_of_reflective`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/CategoryTheory/Monad/Limits.lean#L364-L367)
   exists exactly for a reflective functor into a cocomplete category.

The required equivalence `hasLimitsOfSize_iff_hasColimitsOfSize` is absent from both current
Tau Ceti and the pinned Mathlib; the only similarly shaped source hit is the unrelated opposites
lemma. No open PR matched the declaration name, `AccessibleLimits 7.1.3`, `accessible category` +
`cocomplete`, or any use of `cocomplete`; a broader open-PR search for `accessible` produced nine
results on revalidation, none about accessible-category limits. No non-programme ModelCategoryTheory Intention
exists. Therefore §7.1.3 is ready to implement **in its exact full iff form**, without silently
replacing it by only the easy forward implication already present in `LocallyPresentable.lean`.

## 3. Roadmap B, first required row: GT1.2.01

Fresh GeometricTopology README §1.2 says, for `n ≥ 1`, a boundaryless `n`-manifold `M` and a smooth
embedding `e` into `M` of an open ball of radius `1+δ` in `EuclideanSpace ℝ (Fin n)`:

> define the complement of the embedded closed unit ball as the subtype `M ∖ e(B°)`, `B°` the open
> unit ball, with the smooth structure with boundary `e(Sⁿ⁻¹)` in which interior points keep the
> charts of `M` and the chart near `e(Sⁿ⁻¹)` is `e` composed with radial coordinates
> `(1 ≤ r < 1+δ, θ ∈ Sⁿ⁻¹)`.

Exact `Needs`: **Mathlib `IsManifold`, `Manifold.IsSmoothEmbedding`; Tau Ceti
`TauCeti.SmoothEmbedding`, `TauCeti.chartedSpaceOfIsOpenEmbedding`; Layer 1.1.**

All named input interfaces exist:

- pinned `Mathlib/Geometry/Manifold/SmoothEmbedding.lean:73` has `structure IsSmoothEmbedding`;
- current `SmoothEmbedding/Basic.lean:173` has the bundled structure;
- current `Gluing/Basic.lean:157` has `chartedSpaceOfIsOpenEmbedding`;
- current `Boundary/Collar/Smooth.lean:104` and `Existence.lean:85` provide the existing Layer-1.1
  API to consume, not re-prove.

### Why current main does not already discharge it

Current
[`Boundary/BallExterior.lean`](https://github.com/TauCetiProject/TauCeti/blob/4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1/TauCeti/Geometry/Manifold/Boundary/BallExterior.lean)
uses an arbitrary map `φ : E → X` on the **whole normed space**. Its
`isManifold_ballExteriorChartedSpace` (lines 272–281) takes an `IsOpenEmbedding φ` plus an
`IsLocalDiffeomorph` on that whole space. This is excellent radial infrastructure, but it is not a
public wrapper accepting the literal bundled embedding on the bounded open source ball and
returning the exact subtype/atlas through that `e`. A scan of all current manifold files found no
file containing both `ballExteriorChartedSpace` and `SmoothEmbedding`, and none containing both
`ballExterior` and `restrictOpens`.

Current `SmoothEmbedding/DiscComplement.lean` is not the missing wrapper: its
`twoDiscComplementOpens` is the **open** complement of the union of two closed radius-`1/2` disc
images. It proves membership and a radial-collar-point nonintersection result, not one open-unit-
ball exterior with a smooth manifold-with-boundary/radial atlas.

The correct target therefore retains the actual bounded source-domain `e`, the literal removed
open unit ball, the exact complement subtype, and radial atlas agreement by construction. A
whole-space local-diffeomorphism example, a two-disc open complement, or a set-only equality is a
less faithful substitute.

### Live PR and Intention evidence for GT1.2.01

- [PR #55037](https://github.com/TauCetiProject/TauCeti/pull/55037) is open, updated
  `2026-12-19T14:13:43Z`. Its current body explicitly says it does **not** provide smooth regularity,
  collar arguments or a diffeotopy. Its two changed paths are
  `TauCeti/Topology/Homeomorph/ClosedBall/Basic.lean` and
  `TauCeti/Topology/Homotopy/Isotopy/Extend.lean`. It adds continuous joint families and ambient
  extension, not the smooth source-domain/radial-atlas wrapper.
- The other `#55037`/`#54055` search neighbour, open
  [PR #54055](https://github.com/TauCetiProject/TauCeti/pull/54055), changes only
  `Analysis/Normed/Module/Ball/LinearIsometry.lean`, `LowDimTopology/DehnSurgery/SphereSurgery.lean`,
  and `Topology/Surgery/{Basic,Reparametrize}.lean`. It is topological reflected surgery work, not
  GT1.2.01.
- Exact open-PR searches for `"embedded ball"`, `"radial collar"`, and `ballExterior` each returned
  zero. The open `roadmap/GeometricTopology` + `ball` search returned exactly #55037 and #54055.
- The open GeometricTopology Intention search returned eight issues; none is a dedicated embedded-
  ball-complement implementation claim. The relevant hold is #285.

Thus GT1.2.01 is available as the next B row if a B lane is needed behind the A-priority work.

## 4. Binding GT1.1/GT1.3 administrative hold

[roadmap issue #285](https://github.com/TauCetiProject/TauCetiRoadmap/issues/285) is currently
`open` with labels `roadmap/GeometricTopology`, `intention`, and **`administrative-hold`**. Its body
reserves smooth collar neighbourhoods/collar-specific prerequisites and every gluing API proving or
subsuming full-boundary gluing. Its comments contain an automated expiry on 2026-11-21 followed by
another `claim` on 2026-11-25; expiry is not a release of the binding administrative hold.

Consequently GT1.1 and held full-boundary-gluing rows are not alternatives to the decisions above.
GT1.2.01 is proposed only because it is a separate literal ball-complement wrapper over existing
API, not a reimplementation of the reserved global collar/gluing track. No claim is made here that
GT1.2.04–GT1.2.08 or any other later B row is automatically unblocked.

## Limitations of the audit

- Open-PR searches cover public titles/bodies and the exact changed-file lists of the two GT hits,
  not a formally exhaustive semantic comparison against every line of every open PR. Current-main
  conclusions are based on the full checked-out relevant source trees, not just PR titles.
- This was an eligibility audit, not implementation work. No Lean module was added and no build,
  axiom report, PR receipt, publication or CI result is claimed.
- Live state can move after the timestamps above; rerun the recorded API requests and both
  `fetch`/`rev-parse` checks before actually launching either implementation target.

## Appendix: exact public API search endpoints

Each endpoint below was requested with `Accept: application/vnd.github+json`; raw responses are in
`.scratch/api/`. Percent-decoding is shown only for readability in the parenthetical query text.
The result counts are the counts at the timestamps above.

### A-lane ownership and AL7.1.3

- [ModelCategoryTheory open Intentions](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCetiRoadmap%20is%3Aissue%20is%3Aopen%20label%3Aintention%20ModelCategoryTheory&per_page=100):
  1, #7256 only.
- [`AccessibleLimits` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20AccessibleLimits&per_page=100): 0.
- [`Garner` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20Garner&per_page=100): 0.
- [`algebraic weak factorization` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20%22algebraic%20weak%20factorization%22&per_page=100): 0.
- [`equifier` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20equifier&per_page=100): 0.
- [`inserter` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20inserter&per_page=100):
  0 on revalidation (#58753 had landed upstream).
- [`hasLimitsOfSize_iff_hasColimitsOfSize` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20hasLimitsOfSize_iff_hasColimitsOfSize&per_page=100): 0.
- [`AccessibleLimits 7.1.3` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20AccessibleLimits%207.1.3&per_page=100): 0.
- [`"accessible category" cocomplete` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20%22accessible%20category%22%20cocomplete&per_page=100): 0.
- [all open PRs mentioning `cocomplete`](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20cocomplete&per_page=100): 0.
- [all open PRs mentioning `accessible`](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20accessible&per_page=100):
  9 on revalidation; none concerns accessible-category limits.

### GT1.2.01 and the hold

- [GeometricTopology open Intentions](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCetiRoadmap%20is%3Aissue%20is%3Aopen%20label%3Aintention%20GeometricTopology&per_page=100):
  8; no dedicated GT1.2.01 claim.
- [`"embedded ball"` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20%22embedded%20ball%22&per_page=100): 0.
- [`"radial collar"` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20%22radial%20collar%22&per_page=100): 0.
- [`ballExterior` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20ballExterior&per_page=100): 0.
- [open GeometricTopology PRs mentioning `ball`](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20label%3Aroadmap/GeometricTopology%20ball&per_page=100):
  exactly #55037 and #54055.
- [`"ball complement"` open PRs](https://api.github.com/search/issues?q=repo%3ATauCetiProject/TauCeti%20is%3Apr%20is%3Aopen%20%22ball%20complement%22&per_page=100):
  2, again only #55037 and an unrelated BoundaryElement PR; exact inspection was therefore not
  inferred from the count alone.
- Current primary objects:
  [issue #285 API](https://api.github.com/repos/TauCetiProject/TauCetiRoadmap/issues/285),
  [issue #285 comments API](https://api.github.com/repos/TauCetiProject/TauCetiRoadmap/issues/285/comments?per_page=100),
  [PR #55037 API](https://api.github.com/repos/TauCetiProject/TauCeti/pulls/55037),
  [PR #55037 files API](https://api.github.com/repos/TauCetiProject/TauCeti/pulls/55037/files?per_page=100),
  [PR #54055 API](https://api.github.com/repos/TauCetiProject/TauCeti/pulls/54055), and
  [PR #54055 files API](https://api.github.com/repos/TauCetiProject/TauCeti/pulls/54055/files?per_page=100).
