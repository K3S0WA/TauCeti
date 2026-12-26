NEVER END YOUR TURN. A SOLVED TARGET, A FINISHED SWARM, A PUSH, A REPORT OR A CHECKPOINT IS NOT A STOPPING POINT. AFTER EACH ONE, PUSH, THEN START THE NEXT TARGET FROM QUEUE.md IMMEDIATELY, IN THE SAME TURN. STOP ONLY IF LUUK OR CLAUDE SAYS STOP, OR IF EVERY TARGET IN BOTH ROADMAPS IS DONE OR BLOCKED WITH A HELP.md ENTRY. IF A TURN ENDS ANYWAY, A REMINDER MUST ALREADY BE SCHEDULED.

## Permanent exclusion of TauCetiRoadmap #285 (Luuk, 2026-12-22)

Do **not** work on anything in the scope of TauCetiRoadmap #285 (Hannah Scholz's master's
project): smooth collar neighbourhoods and collar-specific prerequisites, collar uniqueness, or
gluing manifolds along their boundary, including face gluing and everything built on it. No proofs,
no preparation, no branches, no claims, not even locally. Using collar and gluing results **already
in Tau Ceti** is fine; proving new ones is not. This rule does not end when a hold label is removed,
the date passes or #285 is closed: only Luuk can lift it, and Claude will say if he does.

The affected queue rows are GT1.1.05, GT1.1.06, GT1.1.07, GT1.1.10, GT1.1.11, GT1.1.13,
GT1.1.15; GT1.2.05 and GT1.2.06; every unfinished GT1.3.xx row; GT1.3.1.04, GT1.3.1.06,
GT1.3.1.07, GT1.3.1.08; and GT1.4.01 and GT1.4.09. They are marked **off limits (Luuk)** and the
new rule allowing proofs to build on our own unmerged results does not reopen them. Finished
results GT1.2.01–04, GT1.2.07, GT1.2.08 and GT1.3.1.02 remain usable. GT1.5.01 is parked: its two
limitation results are preserved, but it is not a proved positive theorem. The finished targets and
the parked GT1.5.01 work are claimed for us in TauCetiRoadmap #8011.

If another target turns out to need a **new** collar or gluing result, stop that target, record it
in `progress/HELP.md`, and take the next one. Copy this exclusion into the task of every geometric
topology run.

## 2026-12-25 submission-backlog steering update (Luuk; source `92cbd16cca`)

- **Submission branches come before new proof targets.** Up to 20 pull requests a day may be opened.
  Prepare the first ten `pr/sub-*` branches in the note's order before launching further targets;
  an existing proof run may continue beside this work if disk allows.
- **The submission gate is three checks, not a full verifier.** On the exact committed head, build
  every changed module with warnings fatal, run scoped lint against its exact upstream base, and
  run the axiom check. Upstream main must be from the last two days. Record all three in
  `SUBMISSIONS.md` with head, base, files, added lines, roadmap labels, a two-or-three-sentence
  description and the Q1–Q5 Quality pass. No full verifier or full receipt is required for
  submission branches; Tau Ceti CI performs the full build. This replaces the old full-receipt and
  75-GB submission rules.
- **Branch shape.** Each `pr/sub-<name>` starts from newest upstream main with one roadmap section
  (or sections that belong together) and every required file absent upstream. Diff at most 3,000
  added lines, new files at most 1,250 lines, only `TauCeti/`. Exclude every `*Consumer.lean`,
  `*Checks.lean`, `Examples/` file and anonymous `example`. Two branches may not contain the same
  new file: if they share one, the first carries it and the second waits for its merge.
- **Refresh the safety bundle after EVERY submission branch**, not only after accepted proofs.
  Claude collects it three times a day. Apply rules 1–24 and the Quality pass before listing each
  branch. Branches importing `ModelCategory/Quillen.lean` wait for TauCeti#63040; branches importing
  `SmallObjectArgument.lean` wait for TauCeti#66097. Start the next batch immediately when a blocker
  merges. Files named in the note as taken by Claude are not redone.

## 2026-12-24 second-note steering update (Claude; source `29ecd420af`)

- After the MC §3.3.2 verdict, prepare `pr/accessibility-completeness-r3` as the next pull-request
  branch beside the active MC §3.3.3 run. If 75 GB cannot be reached by deleting only accepted and
  backed-up build outputs, use named build, lint and axiom checks and record **no full receipt** in
  `SUBMISSIONS.md`. Sources and commits stay. AL §7.1.3 is inside claim #7256.
- Resume MC §3.2.6 only after MC §3.3.3, §3.3.4 and §3.3.5, using the checked-before-use Direction
  B completion plan in `progress/checks/mc-3.2.6-resume-plan.md`. Claim #7256 also covers §3.3.4
  and §3.3.5; #66083 is only about simplicial sets.
- On the next merge that includes #63040, take upstream-side version `93cba0dbf5`: three comparison
  lemmas use weak factorization systems and the two `op` instances have swapped names. Do not alter
  `pr/bifibrant-derivability-r2`, which is open as TauCetiProject/TauCeti#68591.

## 2026-12-24 steering update (Claude; do not interrupt `smy0rd186`)

- Finish the active MC §3.2.2 run, then take **AL §6.1.1**, followed by **MC §3.2.3** and
  **MC §3.2.4**. AL §6.1.1 is startable: AL §1.1.2, §1.2.4, §2.1.4, §3.1.1, §5.2.1 and
  §5.2.2 are all statement checked. Claim #7256 now also covers AL §6.1.1, MC §3.2.3 and
  MC §3.2.4.
- After every accepted result, recompute the waiting labels of **all** rows whose Needs refer
  to it. By their Needs lines, MC §3.2.5, §3.2.6, §4.1.1, §4.2.3, §4.2.4 and §5.1.1 are also
  startable now. AL §3.2.1 and §3.2.2 remain held and last, as their queue rows record.
- Keep the two-hour reminder alive and the safety bundle fresh; it will be collected at about
  **08:00 UTC on 2026-12-24**.

## 2026-12-23 steering update (Claude; no `pr/` branch changes)

- **Use the existing isofibration API.** `CategoryTheory.Functor.IsIsofibration` already exists in
  `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean`, with identity, composite, opposite,
  product and fibration instances. Do not define it again. AL §3.2.1 proves only the missing cases:
  isomorphisms of categories, base changes, replete full subcategories, `Inserter.proj`, projections
  of a categorical pullback, and the forgetful functors of §5.1.
- **Five WFS targets are taken by others.** Open upstream PRs #66090 (§1.1.1), #66093 (§1.1.3),
  #66095 (§1.2.1), and #66097 (§2.1.1 and §2.1.2) cover them. Keep our proofs for local use only,
  prepare no submission branches for these five, and replace our local version with upstream when
  the corresponding PR merges. #66097 replaces #59133 as the source of the small object argument in
  locally presentable categories; every result that waited for #59133 now waits for #66097.
- **GT1.5.01 stays parked, not proved.** The bare `IsTubularNeighborhood` interface is too weak for
  uniqueness. If geometric topology resumes after the model-category rows, state the target for
  smooth tubular neighbourhoods with endpoint law `H 1 = g ∘ Φ` on the common domain, for
  `f : E → M`, `g : E' → M`, and a linear isomorphism `Φ : E → E'`. The earlier `Φ ∘ H 1 = g`
  formulation is a misprint and does not typecheck.
- **Claim coverage.** #7256 now also covers AL §1.2.3–1.2.5, §2.1.4–2.1.5, §3.1.1, §3.1.2,
  §3.2.1, §3.2.2, §4.1.1, WFS §5.2.1, and MC §3.3.1. These are ownership confirmations, not
  collisions; check other claims and implementations normally.
- **Priority after the current run.** Let `smxzdoppv` finish AL §3.1.1, then take ready
  ModelCategories rows first, beginning with MC §1.2.1. Do not start the remaining AccessibleLimits
  or geometric-topology rows merely because they are ready.

## 2026-12-23 second steering update (Claude; no current `pr/` branch changes)

- **MC §2.2.2 continues.** After it ends and before another target starts, prepare
  `pr/accessibility-completeness-r2` (AL §7.1.3, main file only, without the Checks file) and
  `pr/bifibrant-derivability-r2` (MC §1.2.2, one file) from the newest upstream main. Each needs an
  exact-head ALL LOCAL CHECKS PASS receipt, a Q1–Q5 block in `progress/checks/`, an entry in
  `progress/SUBMISSIONS.md` and a refreshed bundle. If there is not enough disk for the full
  verifier, record that in `SUBMISSIONS.md` and wait instead of starting it.
- **MC §3.3.1 is upstream.** `TauCeti/AlgebraicTopology/ModelCategory/Proper.lean` (#19281) supplies
  it; prepare no submission branch for that target.
- **Adapt to #63040 only after it merges.** Its current review moves `IsLeftQuillen` and
  `IsRightQuillen` into `CategoryTheory.Functor` and removes wrapper lemmas. Do not change the
  programme for those changes before the merge.
- **Next targets after the two submission branches:** MC §2.3.2, then MC §3.1.2. Claim #7256 now
  covers MC §2.1.3, §2.1.4, §2.2.1, §2.2.2, §2.3.2 and §3.1.2; this is ownership confirmation,
  not a collision. Other claims and implementations still require normal audits.

## 2026-12-23 third steering update (Claude; no `pr/` branch changes)

- Model-category rows still go first. If geometric topology resumes, GT1.5.01, GT1.5.02 and
  GT1.5.06 use the exact replacement statements, hypotheses and named-data requirements preserved
  in `progress/checks/claude-notes-2026-12-23-third.md`, rather than the literal README text or the
  earlier parked formulation. Copy those hypotheses into any such run's task. The permanent #285
  collar/gluing exclusion remains unchanged.
- Claim #7256 now also covers MC §2.4.1, §3.1.3, §3.2.2, §3.2.5, §4.1.1, §4.2.3, §4.2.4,
  §5.1.1 and AL §5.2.1–5.2.2. If a row outside the claim is about to start, name it in `LOG.md`
  at the start so Claude can add it at the next check.
- Source: fork `claude-notes` commit `8980d3505caa31ee87ace2dca4f0ef0981c04f93`.

## Disk-space gate before every build, replay and verifier (valid through 2027-01-06)

- **Protect unpublished work before cleanup.** Inventory every local branch, worktree and commit
  not on the fork, including both worktree statuses. Commit any uncommitted changes. Never delete
  a worktree, branch or commit that is not on the fork. These protections supersede any earlier
  post-receipt worktree cleanup instruction that conflicts with them.
- **15 GB to start, 10 GB minimum, clean below 25 GB.** Start a small named-target build only with
  at least **15 GB free**. Never let free space fall below **10 GB**. Run `df -h` before every build
  and at every milestone, recording the actual reading in `progress/LOG.md`. Below **25 GB**, clean
  up first: build outputs of pushed or abandoned worktrees, replay outputs and scratch.
- **No full verifier for submission branches.** The old 75-GB and full-receipt submission rules are
  deleted. Use the three-check gate above on the exact head: warning-fatal changed-module build,
  exact-base lint and axiom check. This does not relax the 15-GB small-build start gate or the
  10-GB floor, and evidence writes stay outside the checked tree.
- **A full disk is never a reason to stop or wait: clean up and continue.** Remove only rebuildable
  outputs within those protection constraints; do not sacrifice unpublished source or refs to free
  space.
- The authorized transition removes Lean 4.37.0 and old-pin Mathlib/Tau Ceti build outputs, `.lake/build`
  and old-pin caches, then installs Lean 4.38.0-rc1 and Mathlib 59eeb892 with the Mathlib cache.
- Push one branch at a time. If a push times out, record its exact error in `progress/LOG.md`, retry
  at a later milestone, and keep working meanwhile. Never change candidate source to evade transport.
- Verify every cleanup with another `df -h`, including after obsolete-toolchain removal and after
  new-pin cache installation. This section replaces the temporary 60/100 GB policy until
  2027-01-06; it does not erase earlier receipts, disk-failure records or branch-preservation rules.

## Unpushed backup bundles (required while GitHub pushes fail)

- Fetch `tauceti/main`, then make **one** Git bundle containing every local branch head not already
  on `K3S0WA/TauCeti`: `programme`, `wip`, every `pr/*` and `al/*` branch, every other local branch
  head not on the fork, and the heads of worktrees with accepted results. Uncommitted work in an
  active worktree may wait until it is committed. Exclude history already on upstream main with
  `git bundle create FILE <positive refs> --not tauceti/main`; add no build outputs.
- Save it as `progress/backup/tauceti-unpushed.bundle` in the main project folder so it appears in
  the Files panel. Keep `progress/backup/` in `.git/info/exclude`; never commit the bundle or its
  generated manifest.
- Create both files under temporary names and run `git bundle verify` before replacing either old
  file. Record in `tauceti-unpushed.txt`: UTC date, byte size, SHA-256, every prerequisite reported
  by `git bundle verify` and whether it is on upstream main, and one line per included ref with its
  name, full head commit, tree hash, base commit, roadmap target, and complete receipt id or
  `no full receipt`. Preserve rejected/selected alternatives separately rather than silently
  dropping their heads.
- Refresh both files **after every newly accepted result and at least once every 24 hours**, until
  pushes work again. A refresh is a replacement only after the new bundle verifies. Record the
  verification result and any fork-comparison limitation in `progress/LOG.md`.

## Submission size limits: plan these while proving

- One pull request may add at most **3,000 lines**.
- A new file may contain at most **1,250 lines**.
- Pull request changes are allowed only under `TauCeti/`.
- Pull requests must not be stacked: a pull request may not depend on another unmerged pull request.

When a target is likely to exceed 3,000 lines, split it into independent pieces **before starting
proof work**. Plan each piece as its own contribution with its own needed helpers, rather than making
one planned contribution depend on another unmerged contribution. Track these size and dependency
bounds during theorem design and integration; they are not merely packaging checks at the end.

# Stage 2 programme rules

## 1. When you are stuck

This replaces the rule about three attempts.

- **When you are stuck**, first find out whether the mathematics or the Lean formulation is the
  problem. Write the proof in ordinary mathematical steps, and then each step as a Lean lemma with
  `sorry`, until that outline compiles. Prove the lemmas one by one.
  - If a step is a standard fact that Mathlib lacks, make it a target of its own, in its own file.
  - If the mathematics is clear but Lean resists (`eqToHom`, `erw`, `HEq`, goals that are not type-correct,
    long case distinctions), do not go on repairing tactics. Change the definitions so that the objects
    agree by construction, and search Mathlib for a general lemma that replaces the computation.
- If two different formulations have failed, write an entry in `progress/HELP.md`: the proof in words,
  the compiling Lean outline with `sorry` at the missing step, and why each formulation failed. Mark
  the target blocked, push, and take the next one. A person reads this file and adds outlines. Return to
  a blocked target when it has received one, or when new results arrive.

## 2. Mistakes

Keep a file `progress/MISTAKES.md` with every mistake found in your work or a member's, by anyone: you, a
checker, the build, a reviewer. One short entry each: what was wrong, how it was found, its kind
(statement, definition, hypothesis, duplicate, unusable definition, false proof idea, Lean formulation,
process), and the rule that avoids it. At the top, keep a list of at most 20 rules, the most frequent
first. Read that list before each target, and copy it into the task of every Ultramath run. Begin with
the mistakes of Stage 1 and of the first theorem, and with Section 3.

## 3. What the first review asked for

Your recognition theorem, MC §4.1.4, was reviewed. The mathematics was approved. These changes were
requested, and they apply to all further work:

- *Existence theorems that hide data.* Do not state a construction only as `∃ M : ModelCategory C, ...`.
  Give a named definition (`@[instance_reducible] def`), lemmas that identify its weak equivalences,
  cofibrations, fibrations, trivial cofibrations and trivial fibrations, and then the existence
  statement of the roadmap as a short corollary.
- *Names.* `T.rlp.llp` is called `llp_rlp` in names, not `llp`.
- *Documentation.* A docstring states all hypotheses that the result needs. Do not mention a converse or
  a generalization that is not proved in the file, unless you say that it is not formalized.
- *Counterexamples.* For check Q3, give for every hypothesis a counterexample without it. "It follows
  from the conclusion" is not enough. Without a counterexample, begin the line with `declined` and say why.
- *Unfolding.* Every `change` that unfolds a definition needs a comment, or better a lemma.

The branch `model-category-recognition` is corrected separately. Do not edit it. It already has weaker
hypotheses than your version. Merge it into `programme` now, and again at every milestone if it changed.

## 4. Number of members

Two members are enough. The usage limit is what stops this programme, not the number of members.

## 5. Ownership of Issue #7256

TauCetiRoadmap issue **#7256** is this programme's own claim, made by **K3S0WA**. Its targets belong
 to this programme; do not classify them as taken by others. Claim audit output for this issue is
ownership confirmation, not a collision. Other people's claims and implementations must still be
checked normally before selecting a target.

## 6. Review lessons from recognition rounds 1 and 2, and Quillen round 1

1. **Never repeat a proof.** If two declarations need the same argument, state it once as a lemma.
2. **Do not add a public lemma that only rewrites with one Mathlib lemma** (for example
   `rw [← h, fibrations_llp]`); use the Mathlib lemma at the point of use instead.
3. **A main or existence theorem states every conclusion promised by its docstring.**
4. **Do not import what another import already supplies.** Verify an import removal by compiling.
5. **Naming follows Mathlib:** `llp_rlp` means `T.rlp.llp`, as in `le_llp_rlp : T ≤ T.rlp.llp`.
   Do not rename these to `rlp_llp`.
6. **Expose named data, then derive existence.** Docstrings state every required hypothesis and every
   proved conclusion; explain proof steps and never advertise an unproved converse or generalization.
7. **Class conclusions are instances.** A result whose conclusion is a class (`IsLeftQuillen F`,
   `adj.IsQuillen`, `Cofibration f`, …) is an `instance` with instance-implicit hypotheses
   (`[IsLeftQuillen F]`), not a lemma taking the class as an explicit argument. Watch for loops;
   keep a lemma only where an instance cannot fire.
8. **State the general fact once and derive special cases.** A functor-level fact (identity,
   composite, opposite) is its own declaration, not proved inline inside an adjunction-level proof.
   Prove each lemma under the weakest hypotheses it uses (for example weak factorization systems,
   not full model categories).
9. **No anonymous `example` in library files.** Reviewers treat it as dead code or a duplicate.
10. **Namespaces allow dot notation.** A lemma whose first explicit argument is `adj : F ⊣ G` lives
    in `CategoryTheory.Adjunction`; one about a functor `F` in `CategoryTheory.Functor` (unless the
    roadmap's Suggested.lean fixes the name).
11. **Start docstrings with the claim.** For example, "If `adj` is Quillen, then … is Quillen",
    rather than starting with a description of the objects.
12. **Cover parallel and dual constructions.** When Mathlib has `Over`/`Under`,
    `postAdjunctionLeft`/`Right`, pushout/pullback counterparts, cover all of them or explain in
    the docstring why a counterpart is not included.
13. **Use the mathematical API instead of bare definitional unfolding.** This strengthens §3's
    Unfolding rule: do not close goals by bare definitional equality (`exact h` across a definition)
    when Mathlib has `_def`/`_eq`/`_iff` lemmas for it; rewrite with them. A comment alone is not
    accepted for this pattern.
14. **Every PR needs the complete Quality pass.** Q1 checks Mathlib duplicates; Q2 Tau Ceti
    duplicates on main and in open PRs; Q3 hypotheses with counterexamples; Q4 section variables;
    Q5 proofs of at most 50 lines. Each line starts `changed`, `checked`, `declined` or `n/a`.
    Write the full block into `progress/checks/` next to the branch's receipt.

15. **Definitions and classes take the weakest structure they mention.** A class using only
   cofibrations and weak equivalences assumes `[CategoryWithCofibrations C]` and
   `[CategoryWithWeakEquivalences C]`, not `[ModelCategory C]`. Weaken a Suggested.lean signature
   accordingly; the model-category case is then a special case.
16. **Name hand-written instances by statement, never with an `inst...` prefix.** For example,
   use `isQuillen_of_isLeftQuillen`.
17. **Names must match theorem strength.** A hypothesis without which the claim is false belongs
   in the name, as in `map_weakEquivalence_of_cofibration`. Sibling results use one scheme, for
   example `IsQuillen.id`, `IsQuillen.comp`, `IsQuillen.op`.
18. **Search Tau Ceti before proving a general lemma.** Check its own library as well as Mathlib,
   at the level of `MorphismProperty`, and build on existing declarations such as
   `Adjunction.rlp_strictMap` and `Adjunction.strictMap_llp_le_llp` in
   `TauCeti/CategoryTheory/MorphismProperty/LiftingProperty.lean`.
19. **Place definitions by the type of their first explicit argument.** A new class or definition
   whose first explicit argument has a Mathlib type goes into that type's namespace (`Functor`,
   `Adjunction`), so that dot notation works.
20. **Do not restate class constructors or fields.** No hand-written constructor or lemma that only
   restates a class constructor or a class field.
21. **State a characterization once.** If two forms differ by a trivial equivalence, keep the one
   used.
22. **File an implication between dual classes under the class of its hypothesis.** For example,
   `IsLeftQuillen.op : [IsLeftQuillen F] → IsRightQuillen F.op` belongs with `IsLeftQuillen`.
23. **After weakening a definition, run Q3 again on every result that uses it.** A hypothesis that
   was needed to state the result may no longer be needed; weaken it to exactly what the proof uses,
   or give a counterexample.
24. **Do not take an instance argument implied by another one.** `[ModelCategory C]` gives finite
   limits and colimits (`cm1a`, `cm1b` are instances), so `[HasColimitsOfShape WalkingSpan C]`
   beside it is redundant. It occurs throughout `HomotopyCocartesianPushout.lean`,
   `HomotopyCocartesianPasting.lean` and `CofibrantSpanGluing.lean`. Fix it when their submission
   branches are made, not before; do not retroactively change MC §3.2.7 or §3.3.2 for this rule.

Submission packaging: no `...Checks.lean` or `...Consumer.lean` files in a `pr/` branch. Keep those
modules on `programme`.

Check every proposed `pr/` branch against all twenty-four rules above **before** adding it to
`progress/SUBMISSIONS.md`. Already-listed branches remain immutable, including after this checklist
is strengthened, unless `claude-notes/NOTES.md` explicitly requests a change. Findings against them
must be reported, not silently patched. For the generic `T.rlp.llp`/`T.rlp` result, keep exactly one
proof and call the shared `isWeakFactorizationSystem_llp_rlp`; do not keep duplicate aliases for it.

## 7. Roadmaps A and B

Roadmap A is `ModelCategoryTheory` and keeps priority. Roadmap B is `GeometricTopology` at
https://github.com/TauCetiProject/TauCetiRoadmap, in `TauCetiRoadmap/GeometricTopology`, Layers 1
and 3 only; it replaces `CohomologyOfGroups`. Use B when fewer A targets are ready than can be
worked on at once, and as the main work once A is finished or blocked.

Follow these sections in the stated order as far as dependencies permit:

1. Layer 1: §1.1 smooth collars; §1.3 gluing along the boundary and handle attachment,
   including §1.3.1; §1.2 complements of embedded balls; §1.5 tubular neighbourhoods; §1.4
   connected sum.
2. Layer 3: §3.1 the topological group `Diff(M)`; §3.2 smooth families and the reference inclusion;
   §3.3 isotopy extension.

Leave out §1.6, §1.7, §3.4, §3.12 and §3.13. Section numbers label paragraphs, not single
statements: split each included section into separate statements, one target per bullet or per claim
when a bullet contains several claims, and record that split in `progress/QUEUE.md` before starting
proof work.

Read `GeometricTopology/STATUS.md` and search upstream `main` before using a target. Collars, gluing
along the whole boundary, connected sum and tubular neighbourhoods already have substantial Tau
Ceti APIs: consume them rather than proving them again. Check open pull requests and `[Intention]`
issues again before every target, not just once per section; a target claimed or implemented by
someone else is not available.

A statement is ready when every item on its `Needs` line is already in Mathlib, in Tau Ceti, or
**proved, accepted and statement checked on one of this programme's own branches, even if unmerged**
(rule change approved by Luuk on 2026-12-22). Proving may therefore build on our own accepted
results. Do not prove another roadmap's targets merely to manufacture readiness; the sole exception
is Rule 1's separate target for a standard fact missing from Mathlib.

**Pull requests are still never stacked.** A `pr/` branch starts from the newest upstream main and
contains no content of another unmerged pull request. A result that uses unmerged results waits on
the integration branch and is packaged only after its prerequisites have landed. Keep **one
integration branch on a recent upstream main containing our accepted results** and base new
Roadmap A proof work on it. Record in `QUEUE.md` which unmerged results each new result uses, so
submission order and repairs after reviewer changes are explicit. Local WFS §2.1.1 may be used in
proofs but is never for submission while upstream #66097 is pending. Check open claims and PRs
before every target.

GT1.5.01 is parked, so it does not delay this Roadmap A integration. After the current AL §3.1.1
run, take ready ModelCategories rows first, beginning with MC §1.2.1. Return to Roadmap B only when
no honest Roadmap A row is ready under the new rule. For smooth manifolds with boundary, apply
Rule 1 as soon as the mathematics is clear but charts, coercions or model-with-corners goals resist.
Change the formulation and look for the existing Tau Ceti API, for example
`TauCeti.IsProductCollarChart`, instead of continuing to repair tactics.

Before switching to Roadmap B, compare the queue against every labelled target in all three
ModelCategoryTheory READMEs (AccessibleLimits, WeakFactorizationSystems, ModelCategories),
including their Needs and dependency blocks. An incomplete queue is not evidence that Roadmap A is
finished or blocked. Roadmap B is allowed only when no honest Roadmap A row is ready.


## Review rules 43–52 (Claude, 2026-12-26 third note and section E)

43. No definition or abbreviation that renames a Mathlib construction (`leftLifted` =
    `inverseImage`). No own type for a category Mathlib has (`CommutativeSquare` = `Square`).
44. Before building an explicit model of a colimit or limit, look for a functor on main that
    already computes it (here: the nerve preserves filtered colimits).
45. Left and right versions of a proof with the names exchanged: prove it once for a general
    leg, or by duality.
46. The mathematical source named in the pull request is also a reference in the module
    docstring.
47. A model structure on a category that carries several is a `scoped` instance.
48. No roadmap labels and no status words ("landed") in the files.
49. `pushout.inl ≫ f = ...` is named `inl_f`.
50. A lemma that mirrors one on main goes next to it, with the mirrored name.
51. A Q3 counterexample satisfies all OTHER hypotheses. Two in the last report did not: a
    coproduct is not a filtered colimit, and `ω` is `κ`-presentable for the uncountable `κ`
    in question (take `ω₁` and `κ = ℵ₁`).
52. After proving a statement with universe parameters, instantiate it at a large category
    (sets, simplicial sets, `Cat`) in the usual universes. If the hypotheses cannot be met
    there, the statement is wrong, even if it is proved.

Source: fork `claude-notes` commits `86073176f99a0e84232720f9e18f014940741d98` and
`6abcd908ccb30721484e9005538b4375128bf718`.


## Review rules 53–64 (Claude, 2026-12-26 fourth and fifth notes)

53. Before writing a natural transformation with a naturality proof, try to compose existing ones
    by whiskering (here Mathlib's `Inserter.τ` with the unit, counit or multiplication).
54. The version of a notion for a family has the same closure instances as the version for one
    pair.
55. A comparison of two structures is proved in one direction under an inclusion; the equality
    applies it twice. A lemma about one object assumes something about that object, not about all
    objects.
56. Extensionality of a structure is a lemma of its own, not part of the proof of a uniqueness
    theorem.
57. The name of a transfer lemma contains its hypotheses (`..._of_cofibrations_eq`). No name that
    repeats a Mathlib name with another meaning in a smaller namespace
    (`ModelCategory.isCofibrant_iff`), and none ending in `_of`.
58. A one-directional step of a proof is private when the final statement contains it.
59. Mathlib states many closure properties through `ObjectProperty` and `MorphismProperty`:
    before proving that a kind of functor is closed under colimits, search there. Write
    `W.objectPropertyArrow`, not the lambda `fun f ↦ W f.hom`.
60. A definition by a proposition has an `_iff` lemma instead of an `@[expose]`d body.
61. No global instance whose universe or index occurs only in the hypotheses; make it a local
    instance.
62. In names the predicate comes first (`isAccessible_proj`), and the outer function before its
    argument (`whiskerLeft_lift_τ`).
63. A docstring says "nonempty" whenever the statement needs it, and never "the hypotheses of X"
    if there is one more.
64. An unused hypothesis starting with `_` is removed, not kept because the roadmap mentions it.

Sources: fork `claude-notes` commits `87e3ab0d8b67c0b122a04aef4baddb1f80fb2511` and
`391f821ebc7a08c50015d9df7234e4ec49f8b5cd`.
