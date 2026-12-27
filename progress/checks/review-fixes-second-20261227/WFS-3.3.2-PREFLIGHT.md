# WFS §3.3.2 preflight — cloven-map local presentability and adjunctions

## Exact target and base

Roadmap `ModelCategoryTheory/WeakFactorizationSystems` §3.3.2 (GKR, Lemma 2.11): for an
accessible weak factorization system, `Clov(L)` and `Clov(R)` are locally presentable;
`Clov(L) ⥤ Arrow C` is a left adjoint isofibration with image `L`, and `Clov(R) ⥤ Arrow C` is a
right adjoint isofibration with image `R`.

Integrated supplier base: `987aa4c88476e11c0d453331c1898c14f27192a0` on
`integrated/wfs-cloven-suppliers`. Its parents' history includes current upstream
`017645e1e702a05c75900a92601120c608b8fde3`, integrated AL §5.1.3, AL §6.1.1, AL §7.1.2–7.1.3,
and WFS §3.3.1. This is local work on unmerged suppliers, not a stacked submission.

Supplier merge `c3d942c4c08ab9a650b1cb1130f736ff436314df` had one unrelated add/add conflict in
`Geometry/Manifold/Morse/Interior.lean`; the byte-identical supplier/programme version was
preserved. Current-main realization then failed because `copoint` and `point` were opaque. The
base repair `987aa4c88476…` exposes those two definitions, matching `lFun` and `rFun`; the original
`Realization.lean` is unchanged. The exact base passes one **2,956-job** `--wfail` build covering
`MorphismProperty.Accessible`, `Cloven`, both cloven-composition modules,
`Endofunctor.Algebra.Limits`, `Endofunctor.Coalgebra.Limits`, and
`Presentable.AdjointFunctorTheorems`. Replay log: `.scratch/second-note-20261227/wfs-supplier-base-build.log`.

## Two independent directions

1. **Left:** worktree `verify-pointed-isofibrations`, branch `wfs/cloven-left-accessible`.
   Prove the `ClovL F` package: local presentability, the forgetful functor as a left-adjoint
   isofibration, and exact image characterization by `L`. Use a new canonical module
   `TauCeti/CategoryTheory/MorphismProperty/ClovenLeftAccessible.lean` unless a different single
   canonical path is justified. Do not edit the right module or supplier refs.
2. **Right:** worktree `verify-al-isofibrations`, branch `wfs/cloven-right-accessible`.
   Prove the dual `ClovR F` package: local presentability, the forgetful functor as a right-adjoint
   isofibration, and exact image characterization by `R`. Use
   `TauCeti/CategoryTheory/MorphismProperty/ClovenRightAccessible.lean` or a justified canonical
   alternative. Do not edit the left module or supplier refs.

Reuse the accessible (co)pointed (co)algebra category theorems, their creation of base
(co)limits, existing forgetful isofibration instances, accessible-completeness equivalence, and
adjoint functor theorems. Do not duplicate them. For the left side, accessibility of `F.lFun`
should follow from accessibility of the middle-object functor and arrow evaluation; colimits are
created by the coalgebra forgetful functor, so accessibility plus cocompleteness gives local
presentability and the adjoint functor theorem gives a left adjoint. Dualize for `ClovR`. The WFS
realization API characterizes maps admitting the corresponding structure, including the retract
closure needed for exact image `L` or `R`; do not substitute a one-way or merely existential
accessibility statement. Choose statements faithful to the full roadmap package and provide an
ordinary-import consumer that checks every conclusion and a concrete image/retract case.

## Gate and constraints

Each member commits only its own `TauCeti/` source and reports exact head/files/checks. Require
changed-module `--wfail` build, every changed-source warning-fatal replay, exact-base scoped lint,
native LocalAxioms, ordinary-import consumers, principal standard-only axiom reports, actual long
lines and declaration spans <=50, and Q1–Q5 with theorem-by-theorem Q3 dispositions. No sorry, new
axiom, `native_decide`, `set_option`, library Consumer/Checks/Examples file or anonymous example.
New files <1250 lines and total additions <3000. Only the standard axioms are permitted.

Launch with exactly **2 members, 400 steps, 720 minutes, moonshotai/kimi-k3.1-pro, maximum
reasoning**. If the tool returns 8 members, stop it unused and record a HELP entry rather than
retrying indefinitely. Coordinator independently verifies both candidates and their integration.
No MC §4.2.3, Reedy, collars, gluing, push, PR, issue, comment, full verifier or external CI.
Use the pinned wrapper with absolute worktree and consumer paths, TMPDIR=repo/.scratch, and one
build at a time per worktree. Disk >=15 GiB before every build/replay and never below 10; members
share the small VM and their two builds may be slow. Do not start coordinator builds in a member's
worktree while it is active.
