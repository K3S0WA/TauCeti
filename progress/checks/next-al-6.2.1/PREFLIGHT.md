# AL §6.2.1 preflight and launch specification

## Exact target

Roadmap `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md` §6.2.1: let
`F : K ⥤ M` be an accessible functor between accessible categories and `P` a replete full
subcategory of `M` that is accessible and accessibly embedded. Prove that `P.inverseImage F` is
accessible and accessibly embedded in `K` (AR, Rem. 2.50; HTT, Prop. A.2.6.5 and Cor. A.2.6.7
for presentable categories).

The roadmap proof route identifies the preimage with the strict pullback of `P.ι` along `F`,
uses the strict/pseudo equivalence of §3.2.2, accessibility of the pseudopullback from §6.1.1,
and `Equivalence.isAccessibleCategory`. Needs: §3.2.2, §6.1.1.

The public result must be cardinal-free: no residual `IsCardinalAccessibleCategory` or chosen
regular-cardinal premise is allowed. Accessible embedding is represented by the usual existence
of a regular `κ` with `P.IsClosedUnderCardinalFilteredColimits κ`. The inverse-image closure
instance already exists in pinned Mathlib
`ObjectProperty/IsClosedUnderCardinalFilteredColimits.lean:88–93`; consume it and do not add a
duplicate instance or wrapper. The genuinely new mathematical content is accessibility of
`(P.inverseImage F).FullSubcategory`, plus any honest existential packaging needed for the roadmap
conclusion.

## Exact checked base and suppliers

Base: `7b7744f215b7f7f361fce5383e082c3120c0e9c4` on
`integrated/al-preimage-suppliers`. Its parent is merge `dd890133fd8a9ee5891528bb4c79c174cf6d1d31`
of programme `0bf468b4b75114d956e9efea5e3ae31c8d5a2689` and AL §5.1.3 integration
`5f49f24ebe36f92487f2e7ff5a37227e02d9dd65`, followed by current public #70400 commit
`1e9295edf92ff9af112b2ed607ed8cde64dfb9d0`. AL §6.1.1 `b6daf0449b8…` and AL §3.2.2
`5c005618f731…` are ancestors of the base.

The old-local algebra layout was not used. Five merge conflicts selected current canonical APIs;
old branches remain preserved. #67569 has landed upstream as `b328f83c982…`, and its two
isofibration files are identical to those in the local integration. #70400 remains open; its new
head was inspected and cherry-picked cleanly before the base gate.

Base gate `.scratch/next-al-6.2.1/base-review.sh` passed at the exact clean base:

- **3,082-job** sixteen-module `--wfail` build;
- all sixteen exact-source warning-fatal replays;
- five existing consumers and **60 standard-only axiom reports** (28 AL §6.1.1, 16 strict/pseudo,
  14 forgetful creation, 2 Q3);
- native LocalAxioms **875 declarations, zero violations**;
- actual long lines pass and target declaration spans are at most **46**;
- disk about **21 GiB free**, with every build/replay above the 15-GiB start threshold.

This is a local supplier-base gate, not a full verifier, full-library build, external CI or PR lint
claim. See `BASE_REVIEW.md`.

## Current ownership and duplicate checks

Fresh upstream main is `3ce8edf408412d482e05216b92902dc284404891`. Current-main searches found
no accessibility theorem for an inverse-image full subcategory. Exact open-PR searches for
AccessibleLimits §6.2.1 and preimage/accessibly embedded returned zero. A broader
`inverseImage IsAccessibleCategory` search found only this programme's #71118, whose inspected
statement is inserter accessibility, not the preimage theorem. No competing implementation was
found.

The only open Intention match is this programme's own TauCetiRoadmap#7256, which explicitly lists
AL §6.2.1 as next/in progress. Treat this as ownership confirmation, not a collision. Recheck exact
names on main and open PRs again at acceptance.

## Directions and file ownership

1. **Strict-pullback route.** Worktree `verify-al-isofibrations`, branch
   `al/accessible-preimage`, edit only new canonical
   `TauCeti/CategoryTheory/Presentable/InverseImageAccessible.lean`. Construct a canonical
   equivalence between `(P.inverseImage F).FullSubcategory` and
   `StrictCategoricalPullback F P.ι`, compose it with the accepted `categoricalPullbackEquivalence`,
   and transport accessibility back through the equivalence. Use repleteness to obtain the
   inclusion's isofibration, and use the accepted pseudopullback accessibility theorem. Consume
   Mathlib's inverse-image filtered-colimit closure for the accessibly-embedded conclusion.
2. **Direct pseudopullback route.** Worktree `verify-pointed-isofibrations`, branch
   `al/accessible-preimage-direct`, edit only new canonical
   `TauCeti/CategoryTheory/Presentable/AccessiblePreimage.lean`. Construct a direct equivalence
   between `(P.inverseImage F).FullSubcategory` and `CategoricalPullback F P.ι`: the forward object
   uses the identity iso, while the inverse uses repleteness to transport membership along the
   pseudo object's iso. Apply the accepted pseudopullback accessibility result directly and
   transport accessibility through the equivalence. Consume the existing filtered-colimit closure.
   This is an independent construction, not a repackaging of the strict-route helper.

Both directions must expose the full cardinal-free roadmap result with exactly the intended
accessibility, repleteness and accessible-embedding hypotheses. Do not stop at a conditional
cardinal-indexed helper. Use canonical existing categories and equivalences; no parallel preimage
category, compatibility wrapper, duplicate closure instance, or alias. Keep universe parameters
independent and use ordinary imports.

## Consumers and Q1–Q5

Consumers must infer/apply the final public API at concrete identity data on `Type` (or another
ordinary accessible category), exhibit a genuine preimage object, and check both accessibility and
an actual filtered-colimit closure instance. Include enough explicit signatures to expose hidden
cardinal or smallness premises and principal `#print axioms` reports, standard-only.

- Q1/Q2: distinguish Mathlib's existing inverse-image closure and equivalence-invariance from the
  genuinely new accessibility/equivalence construction; search exact names and canonical paths on
  main and open PRs.
- Q3: every retained logical premise needs a genuine counterexample satisfying the other premises,
  or an explicit `declined` reason. In particular, do not claim that the roadmap's remark about
  repleteness is itself a compiled counterexample.
- Q4: no section-variable leakage, universe inflation or residual cardinal premise.
- Q5: declaration spans <=50, source lines <=100, each new file <1250.

No MC §4.2.3, Reedy, collars, gluing, push, PR, issue, comment, supplier/immutable-ref edit, sorry,
new axiom, native_decide, set_option, library Consumer/Checks/Examples file or anonymous example.
Use the pinned wrapper with absolute worktree and consumer paths; existing pinned packages are
linked. Require exact-head changed-module `--wfail` build, exact-source warning-fatal replay,
exact-base lint, native LocalAxioms, ordinary-import consumers and principal standard-only axiom
reports. Disk >=15 GiB before every build/replay and never below 10; one build per worktree and a
proper background job or explicit long timeout. Read AGENTS.md, progress/RULES.md and the top 20
rules in progress/MISTAKES.md before editing.

Launch only with `members=2`, `member_steps=400`, `minutes=720`,
`moonshotai/kimi-k3.1-pro`, maximum reasoning. Coordinator independently verifies and integrates
at most one canonical route, reruns the combined gate, and records/refreshes the safety bundle.
No full verifier, external CI or public action is authorized by this preflight.
