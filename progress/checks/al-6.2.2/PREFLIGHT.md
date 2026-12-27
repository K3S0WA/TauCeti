# AL §6.2.2 preflight — accessible intersections of replete full subcategories

## Target and ownership

Prove: the intersection of a small family of accessible, accessibly embedded replete full
subcategories of an accessible category is accessible and accessibly embedded.

Needs AL §6.2.1 (accepted and integrated at `1fc9cbd0b80e849b5f97b22c9633ea7607a2dc47`) and
AL §1.1.3. Claim coverage is confirmed by the ninth note. Current upstream contains only the
solution-set docstring about accessible embedded classes, not the intersection implementation.
A GitHub open-PR search for `"accessibly embedded" intersection` returned zero on 2026-12-27.

## Exact integrated base

* Worktree: `verify-cat-presentability`.
* Branch: `integrated/mc-cat-model`.
* Exact base: `34e02c832473d151d8d482d1b3f988cbabc08856`.
* Current upstream main: `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`.
* Exact-base prerequisite build of `Presentable.AccessiblePreimage` and
  `Presentable.AccessibleLimits`: **2,926 jobs, PASS**.
* Accepted Cat and pseudo-generating results are preserved; do not edit their files.

Choose a canonical module for the intersection proof, for example
`TauCeti/CategoryTheory/Presentable/AccessibleIntersection.lean`. Reuse the existing
`ObjectProperty` infimum, full-subcategory, accessible-preimage, filtered-colimit and
categorical-pullback APIs. The small-family index must remain explicit, with no hidden large-family
or arbitrary-cardinal assumption.

## Gate and constraints

Require an exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint, native LocalAxioms, ordinary-import consumers and
principal standard-only axiom reports, actual long lines and declaration spans at most 50, and a
Q1–Q5 pass with theorem-by-theorem Q3. Include a concrete downstream instantiation showing the
intersection's exact object predicate and accessible embedding. No `sorry`, new axiom,
`native_decide`, `set_option`, library Consumer/Checks/Examples file or anonymous example.
Additions <3000 and new files <1250 lines. Do not weaken the statement to binary intersection only.

Use the pinned wrapper with absolute paths and TMPDIR=repo/.scratch, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete any source, ref,
package, build output, worktree or scratch directory. Coordinator builds are paused while the
member works. No full verifier, external CI, push, PR, issue, comment, collar/gluing work, Reedy
work, cell-complex work or further MC4.2.3/MC4.3.2 follow-up. Record exact head/files/checks/gaps
and do not claim success with an unrun gate.
