# AL §3.2.1 launch specification — prepared, pending final review acceptance

**Status:** do not launch until all four fifth-note review repairs are accepted. Read PREFLIGHT.md,
AGENTS.md, progress/RULES.md and the top 20 recurring rules in progress/MISTAKES.md before editing.

Coordinator first creates a local integration base from public #70400 head
`5a134a36e7e9dad7a5426d9fd3fe655e30f3be5b`, merges #67569 exact head
`d60f5d6d61ea242166d50995db45abc20e147e7d` without altering either supplier, and verifies the
combined tree/cache. These are local unmerged prerequisites, not submission branches and not
permission to open a stacked PR. If either supplier has landed, use the corresponding upstream
commit instead and record the substitution. Do not use the stale local `a173959fef…` layout.

Use two directions with disjoint assigned files:

1. **Base change:** in `TauCeti/CategoryTheory/Limits/Shapes/Pullback/Categorical/Strict.lean`,
   prove the canonical isofibration of the strict-pullback projection along an isofibration `P`,
   with the other functor arbitrary. Use the strict object equality and the existing
   `P.exists_iso_lift`/`IsHomLift` API. Preserve unrelated universes. Do not assert that the
   projection along the arbitrary functor is an isofibration. Avoid compatibility wrappers and
   duplicated transports.
2. **Pointed/copointed:** in `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`, prove the forgetful
   functors of pointed algebras and copointed coalgebras are isofibrations. Transport structure
   along the underlying isomorphism, prove unit/counit by naturality and the original law, and
   construct lifted isomorphisms using the structure's `Hom.ext` API. Reuse #67569's four existing
   instances rather than duplicating them. A common `isoMk` helper is acceptable only if it is the
   canonical reusable construction, not a one-use compatibility alias.

Both directions: no MC §4.2.3, Reedy, collars, gluing or other excluded rows; no push, PR, issue,
comment or change to supplier/immutable refs; no sorry, new axiom, native_decide, set_option,
library Consumer/Checks/Examples file or anonymous example. Use the pinned wrapper with absolute
worktree and consumer paths. Disk at least 15 GiB before every build/replay, never below 10 GiB.
Only TauCeti files, new files below 1250 lines, lines <=100, declaration spans <=50.

Require exact-head changed-module `--wfail` build, every changed-source warning-fatal replay,
exact-base lint, native LocalAxioms, ordinary-import consumers and principal standard-only axiom
reports. Consumers must infer the base-change instance and instantiate both forgetful instances
at the identity pointed/copointed structures. Redo Q1–Q5: compare exact names and statements with
main and open PRs, give valid Q3 dispositions, check section variables, and run the span checker
on actual sources. Commit and report exact head/files/checks/gaps. Coordinator independently
verifies, integrates both directions on the supplier base, reruns the combined gate, then records
and refreshes the safety bundle before AL §3.2.2.

## Recurring rules copied from MISTAKES.md (required in every run)

1. Never weaken, add, or hide a hypothesis or relocate the mathematical content into assumptions.
2. Compare statements and definitions hypothesis-by-hypothesis with the roadmap and source before proving.
3. When Lean resists, change the formulation so objects agree by construction; do not iterate fragile
   eqToHom, erw, HEq, or case-split repairs.
4. Every new definition needs a public introduction/elimination API and a concrete downstream witness.
5. Audit every hypothesis and instance: give a counterexample without it or mark the Q3 line declined.
6. Existence theorems must expose a named construction and class-identification lemmas before a short
   existence corollary.
7. Use llp_rlp for T.rlp.llp in declaration names.
8. Document every needed hypothesis; never advertise a converse/generalization absent from the file.
9. Do not accept a compiling conditional helper as the full roadmap theorem.
10. Keep generic definitions/lemmas out of roadmap-specific files unless that is their canonical home.
11. Avoid undocumented change/definition unfolding; use an API lemma or add a specific comment.
12. Give explicit non-vacuity examples and any roadmap Checks, or record precisely why deferred.
13. Prefer a general existing Mathlib result to a new computation or parallel implementation.
14. A failed global instance declaration must be explained, not hidden behind typeclass synthesis tricks.
15. Submit no checker result whose accessibility, smallness, uniformity, or quantifier scope is uncertain.
16. Keep verification worktrees and Lake outputs aligned with the actual checkout being checked.
17. Run the PR-shaped scoped verifier only on committed TauCeti-only changes; programme records belong
    in separate commits/worktrees.
18. Record a false proof idea before pursuing another formulation; two failed formulations require
    progress/HELP.md and a blocked entry.
19. Save the exact failing Lean output and helper state on wip; unverified code is never claimed proved.
20. Keep one mathematical topic per target commit and tag corrections to earlier targets explicitly.

Launch limits, mandatory: `members=2`, `member_steps=400`, `minutes=720`, model
`moonshotai/kimi-k3.1-pro`, maximum reasoning. These are two independent mathematical directions,
not alternative packagings of the same proof.
