# AL §3.2.2 preflight and launch specification

## Exact target and base

Roadmap `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md` §3.2.2: for an
isofibration `P : E ⥤ B` and arbitrary `F : A ⥤ B`, the functor from the strict pullback of
categories to `CategoricalPullback F P`, sending `(a,e)` to `(a,e,𝟙)`, is an equivalence compatible
with the projections to `A` and `E`. Joyal–Street, Theorem 1; the proof route is fully faithful for
any `P`, with essential surjectivity obtained by lifting the structure isomorphism through `P`.

Use integrated AL §3.2.1 head `8dafcc8b55e1dce6f82840bb8ed213d55039bb2d`. Its full combined gate
passed: 2,166 jobs, both source replays, all consumers, six standard-only principal axiom reports,
native 207/0, exact-base lint on 207 declarations and spans <=34. This remains a local unmerged
supplier base, not permission for a stacked PR.

`StrictCategoricalPullback` supplies fields `fst`, `snd`, `eq`, `Hom.fst`, `Hom.snd`, `Hom.eq`,
`hom_ext`, `π₁`, `π₂`, their object/map equations, and `π₁_comp_eq_π₂_comp`.
`CategoricalPullback` supplies `fst`, `snd`, `iso`, `Hom.fst`, `Hom.snd`, `Hom.w`, `hom_ext` and
`mkIso`. `Functor.IsEquivalence` packages `Faithful`, `Full` and `EssSurj`; `F.asEquivalence`
produces the actual `C ≌ D`. Use these canonical APIs, not a parallel strict-pair type.

## Two directions

1. **Comparison and fully faithful.** In worktree `verify-al-isofibrations`, new branch
   `al/strict-pseudopullback-fully-faithful`, edit only
   `TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/Strict.lean`. Define the canonical
   comparison functor using `eqToIso X.eq`; prove full and faithful for arbitrary `P`. Expose the
   object/morphism and projection equations needed downstream. Do not assume `P.IsIsofibration`
   for these declarations.
2. **Essential surjectivity and equivalence.** In worktree `verify-pointed-isofibrations`, new
   branch `al/strict-pseudopullback-ess-surj`, edit only the same canonical file. Use
   `P.exists_iso_lift` on the pseudopullback structure isomorphism, construct the strict object
   with the resulting object equality, and exhibit the required pseudopullback isomorphism using
   `mkIso`/`hom_ext`. Prove `EssSurj` and package `Functor.IsEquivalence`/`asEquivalence`, with
   projection compatibility. A private or duplicate comparison definition may be used for the
   standalone branch; on integration the coordinator will keep m1's single public definition and
   reconcile the proofs rather than retain aliases.

Each direction commits and reports its exact head/files/checks. Coordinator independently verifies,
integrates on `integrated/al-isofibration-suppliers`, and reruns the combined gate, including a
non-vacuity consumer and both projection equations. The final source must have one canonical
comparison definition and one equivalence API.

## Q1–Q5 and non-vacuity

- Q1/Q2: live searches on 2026-12-26 found zero open-PR hits for `StrictCategoricalPullback` and
  only #67569, #70400 and a lexical false positive for `isofibration`. No competing strict-vs-pseudo
  equivalence was found. Recheck exact names at acceptance.
- Q3: essential surjectivity requires isofibrancy. Use the roadmap's two distinct object inclusions:
  their strict pullback is empty while their pseudopullback is a point. Full faithfulness needs no
  such hypothesis. Any retained logical premise not given a counterexample must be marked declined.
- Q4: preserve unrelated object/morphism universes and avoid section-variable leakage.
- Q5: declaration spans <=50, source lines <=100, new files <1250.
- Consumer: instantiate the identity isofibration and the two-inclusion counterexample shape;
  check the comparison and both projection equations, the equivalence, and standard-only principal
  axioms. Do not use a vacuous example as the only witness.

## Constraints and verification

No MC §4.2.3, Reedy, collars, gluing, push, PR, issue, comment, supplier/immutable-ref edit, sorry,
new axiom, native_decide, set_option, library Consumer/Checks/Examples or anonymous example. Use
the pinned wrapper with absolute worktree and consumer paths. Disk >=15 GiB before every
build/replay and never below 10; only one build per worktree at a time. Use a proper background job
or an explicit long timeout for Lean.

Require exact-head changed-module `--wfail` build, every changed-source warning-fatal replay,
exact-base lint, native LocalAxioms, ordinary-import consumers and principal standard-only axiom
reports. Read progress/RULES.md and the recurring rules in `next-al-3.2.1/LAUNCH.md` before editing.
Launch only with `members=2`, `member_steps=400`, `minutes=720`, `moonshotai/kimi-k3.1-pro`, maximum
reasoning. No full verifier, external CI or public action is claimed by this preflight.
