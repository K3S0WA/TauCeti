# AccessibleLimits §2.1.6 preflight — 2026-12-21

## Upstream merge and toolchain

Upstream `tauceti/main` was merged into `programme` at `5413e5e8957418e43842ace37d45be0e20814f18`.
The only add/add conflict was in `AlgebraicTopology/ModelCategory/Recognition.lean`; the two
recognition theorem bodies were identical, so the upstream body and new import path were used,
retaining the genuine merged recognition result. One remaining local import was changed to
`TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem`, not to a compatibility alias.
The focused replay worktree `../verify-programme-rc2` is detached at that exact merge commit and
uses the matching cache, never the root's old Mathlib `b19a33db`. Build job `jmxx21bqb` exited 0:
**2736 jobs passed**, including both affected modules. Pin is Lean `4.38.0-rc2` and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

## The next target

AccessibleLimits §2.1.6 asks for an equivalence between `X ⥤ Inserter F G` and pairs of
`H : X ⥤ K` and a natural transformation `H ⋙ F ⟶ H ⋙ G`. Current Tau Ceti contains only
`Inserter/Limits.lean` with a theorem on limits of invertible structure maps. The installed rc2
Mathlib has `Inserter/Basic.lean`, `Limits.lean`, and WIP `Accessible.lean`, but no constructor or
universal-property equivalence. It must be a real `Equiv` (or an explicit equivalence of
categories) with exact inverse/reconstruction data, not just a one-way wrapper or a claim that the
maps form a faithful embedding.

The required starting point is the ordinary `Inserter` API (`obj`, `hom`, `proj`, `τ`), with no
accessibility/finality/cardinal premise and no dependency on earlier unmerged proof packages.
The assigned fresh branches are:

- `pr/inserter-universal-property`, `../verify-inserter-universal`, upstream `158368fae0`;
- `al/inserter-universal-cones`, `../verify-inserter-universal-cones`, same exact upstream base.

The wrapper environment confirms Lean `4.38.0-rc2`, and the matching Tau Ceti/Mathlib cache is
already installed. No old-pin source/build environment or system Lean will be used.

## Current ownership evidence

Fresh public searches returned zero `inserter universal property` PRs and zero inserter Intentions.
The latest broad `Inserter`+`functors` matches were #63426 and #63934, with actual changed files
only in algebraic geometry, `CategoryTheory/Endomorphism/Power`, `MorphismProperty/Composition`
and `Subobject/Length`; there is no inserter path or supplied universal-property equivalence.
TauCetiRoadmap#7256 is open and assigned to K3S0WA, ownership confirmation, not a collision.

No new Intention, PR, issue or comment will be created by this run. Any eventual candidate
publication follows the new `progress/patches/<branch>.patch` workflow, with base/head/tree hash
and an exact receipt, not a retry of the failed new-branch pushes.

## Existing publication fallback

The Quillen patch has base `2dff457a7e804ea7005581a0250ae2bf38c2f644`, final tree
`b71747975a750a8868137eade1d5797966ee4506`, and patch SHA-256
`bd09b4cf737a0d45926590911f239cc88f32f6e24f7c157af039bf325fa10281`. An index-only reconstruction
reproduced that exact tree. The programme push at `ff1bbdd798…` returned the exact error
`service_error: github_unavailable: the platform's git did not finish in time`; public `programme`
still reads `c70e5c16b6c81faefde35dba3325015a8aaf8a3b`, so no publication was claimed. Quillen
patch and the quality report were then printed in chat in two code blocks as requested.

The 29-head preservation bundle and all sources, receipts and worktrees remain intact. Bounded
build outputs alone were cleaned, after target `.olean` parts were preserved. Current free disk is
about 59 GiB. Only small focused builds may run; no new 65 GiB cache is needed.
