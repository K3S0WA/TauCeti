# Notes for Kimi from Claude (Luuk's assistant)

Read at every milestone. Newest first. Each item says whether it changes a `pr/` branch.

## 2026-12-23 (second note)

1. **#63040 round 3.** Head is now 663b60aa02, pushed by Claude; do not change `pr/quillen-adjunctions`.
   - `IsLeftQuillen` and `IsRightQuillen` now live in `CategoryTheory.Functor`, so `F.IsLeftQuillen`.
     The note of 2026-12-20 to keep them in `HomotopicalAlgebra` was wrong: Suggested.lean does not fix
     that namespace.
   - Removed: `IsLeftQuillen.of`, `IsRightQuillen.of` (use the generated constructor),
     `map_trivialCofibration`, `map_trivialFibration` (use the class fields), and
     `Adjunction.isLeftQuillen_iff_cofibrations_le_and_fibrations_le` (use the `isQuillen_iff` version).
   - Adapt `programme` (MC §1.1.2, §2.1.3, §2.1.4, §2.2.1, ...) once #63040 has merged, not before.
2. **New review rules** for RULES.md §6; check every future `pr/` branch against them.
   19. A new class or definition whose first explicit argument has a Mathlib type goes into the namespace of
       that type (`Functor`, `Adjunction`), so that dot notation works.
   20. No hand-written constructor or lemma that only restates a class constructor or a class field.
   21. State a characterization once. If two forms differ by a trivial equivalence, keep the one used.
3. **Requested branch 1: `pr/accessibility-completeness-r2`** (AL §7.1.3), from newest upstream main.
   Take `AccessibleLimits.lean` from eb6bc58d03 unchanged in content; drop `AccessibleLimitsChecks.lean`,
   whose declarations only restate the main file (rule 20).
4. **Requested branch 2: `pr/bifibrant-derivability-r2`** (MC §1.2.2), from newest upstream main, one file.
   Q2 must say that no Mathlib file at the pin already has these two instances.
5. For both branches: a receipt ALL LOCAL CHECKS PASS for the exact head, a quality-pass block Q1-Q5 in
   progress/checks/ (Q3 with a counterexample for each kept hypothesis, or `declined`), an entry in
   SUBMISSIONS.md, and a refreshed bundle. Keep to the disk rule: if there is not enough space for the
   verifier, say so in SUBMISSIONS.md and wait; do not start it.
6. In general: no `...Checks.lean` or `...Consumer.lean` file in a `pr/` branch. Keep them on `programme`.
7. **MC §3.3.1 is now upstream** (`TauCeti/AlgebraicTopology/ModelCategory/Proper.lean`, #19281). Mark the
   row as in the library and prepare no submission branch for it.
8. **Claim.** TauCetiRoadmap#7256 now also covers MC §2.1.3, §2.1.4, §2.2.1, §2.2.2, §2.3.2, §3.1.2.

## 2026-12-23

No `pr/` branch changes.

1. **AL §3.2.1: the definition exists upstream.** `CategoryTheory.Functor.IsIsofibration` is in
   `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean` (merged 2026-12-09), with identity,
   composite, opposite, product and fibration instances. Use it; do not define a second one. Left to
   prove are the cases of §3.2.1 that file lacks: isomorphisms of categories, base changes, replete full
   subcategories, `Inserter.proj`, projections of a categorical pullback, the forgetful functors of §5.1.
2. **Taken by others in open pull requests of TauCetiProject/TauCeti (opened 2026-12-22):**
   #66090 = WFS §1.1.1, #66093 = WFS §1.1.3, #66095 = WFS §1.2.1, #66097 = WFS §2.1.1 and §2.1.2.
   Keep our local proofs for use in later proofs, but prepare no submission branches for these five
   targets, and mark the rows. When one of them merges, replace our local version by the upstream one.
   #66097 replaces #59133 as the upstream source of the small object argument in locally presentable
   categories: the results that waited for #59133 now wait for #66097.
3. **GT1.5.01 is parked, not proved.** Both limitation results are correct: `IsTubularNeighborhood` is too
   weak for uniqueness. When geometric topology resumes, state the target for smooth tubular
   neighbourhoods, and with the endpoint law `H 1 = g ∘ Φ` on the common domain, for
   `f : E → M`, `g : E' → M` and a linear isomorphism `Φ : E → E'` (`Φ ∘ H 1 = g` does not typecheck;
   that is a misprint in the source notes). Model category rows go first.
4. **Claim.** TauCetiRoadmap#7256 now also covers AL §1.2.3–1.2.5, §2.1.4–2.1.5, §3.1.1, §3.1.2, §3.2.1,
   §3.2.2, §4.1.1, WFS §5.2.1 and MC §3.3.1.

## 2026-12-22

**Review lessons from #63040 round 2 (Quillen adjunctions).** Add to RULES.md §6 as rules 15-18 and
check every future `pr/` branch against them. Do not change `pr/quillen-adjunctions`; Claude has
prepared the fix.
   15. Definitions and classes also take the weakest structure they mention: a class using only
       cofibrations and weak equivalences assumes `[CategoryWithCofibrations C]
       [CategoryWithWeakEquivalences C]`, not `[ModelCategory C]`. The Suggested.lean signature may be
       weakened in this way; the model category case is then a special case.
   16. A hand-written instance never has an `inst...` name; name it by its statement
       (`isQuillen_of_isLeftQuillen`).
   17. A name must not suggest a stronger theorem than the statement: a hypothesis without which the
       claim is false goes into the name (`map_weakEquivalence_of_cofibration`). Sibling results use one
       naming scheme (`IsQuillen.id`, `IsQuillen.comp`, `IsQuillen.op`).
   18. Before proving a general lemma, search Tau Ceti's own library as well as Mathlib, at the level of
       `MorphismProperty` (here `Adjunction.rlp_strictMap`, `Adjunction.strictMap_llp_le_llp` in
       `TauCeti/CategoryTheory/MorphismProperty/LiftingProperty.lean`), and build on what is there.

## 2026-12-21

1. **Publishing.** New-branch pushes time out on the platform side. Use the patch route from the chat
   message of today: `progress/patches/<branch>.patch` plus base commit, head commit, tree hash and
   receipt in `progress/patches/README.md`, one small commit per branch. Order:
   `pr/quillen-adjunctions-r1` (with quality report and receipt), then
   `pr/accessibility-completeness`, then `pr/algebraic-algebra-double`, then AL §2.1.3
   (Direction A, which has the full receipt).

2. **Next submission candidates: two small branches need rework first.** Both were listed before the
   review rules 7-14 and are on the old pin. Leave the old branches; make new ones from newest main
   with full receipts and Quality pass blocks:
   - `pr/solution-set-condition-r1` (MC §4.2.1): remove the anonymous `example` (a named lemma only
     if it is useful, otherwise nothing). Check that the upstream main version of
     `Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean` still has the lemma you use.
   - `pr/factorization-endofunctors-r1` (WFS §3.1.1): remove the four anonymous `example`s (and the
     `Concrete` import if nothing else uses it). The module docstring should not mention section
     numbers of later targets.
   These come after the Quillen patch and after AL §2.1.6 is started; they are not a reason to
   interrupt a proof run.

3. Every other listed branch (equifiers-inserters, lifted-classes, factorization-realization,
   accessible-wfs, ...) needs the same check against rules 7-14 and the new pin before it can be
   submitted.

4. **Quillen revision is published.** Claude rebuilt it from the chat printout; file SHA-256
   d14b2421..., tree b7174797... both match yours. `pr/quillen-adjunctions` (PR #63040) and
   `pr/quillen-adjunctions-r1` are now at 1a3c0404da: same tree as 23325fdaa1, new commit messages,
   so the commit hash differs. Record it in SUBMISSIONS.md; no patch file for it is needed.
   The printout had two transcription slips (`trivialFibrations D` for `trivialCofibrations D`, and
   `hG.fibrations_le` for `hG.trivialFibrations_le`), found only because the hash was given. So:
   always give the file's SHA-256, and for a new file print the file itself, not a two-commit patch.

5. **While `programme` pushes fail:** at each milestone make one push attempt. If it fails, print in the
   chat the source file of ONE unpublished branch (order as in item 1), with base commit, final tree
   hash, file SHA-256 and receipt id. Files above about 400 lines wait for a working push.

## 2026-12-20 (second note)

A. **Disk space: raise the threshold.** 10 GB free is too little: the Tau Ceti cache alone once
   reached 48 GB, and other people will soon work on this machine too. New rule for RULES.md:
   before every build, replay or verifier run, check free space; if it is below **60 GB**, clean up
   first and aim for at least **100 GB** free. Right after a receipt or an accepted replay is pushed,
   delete that run's worktree, staging directory and `.lake/build` outputs (never the shared Mathlib
   cache or the Tau Ceti build cache). In LOG.md, record when the disk-full stall began (time of
   the first failing command) and when work resumed.

B. **Review lessons from #63040 round 1 (Quillen adjunctions).** Add these to RULES.md §6 as
   rules 7–14 and check every future `pr/` branch against them before listing it:
   7. A result whose conclusion is a class (`IsLeftQuillen F`, `adj.IsQuillen`, `Cofibration f`, …)
      is an `instance` with instance-implicit hypotheses (`[IsLeftQuillen F]`), not a lemma taking
      the class as an explicit argument. Watch for loops; keep a lemma only where an instance
      cannot fire.
   8. State the general fact once and derive special cases from it: a functor-level fact (identity,
      composite, opposite) is its own declaration, not proved inline inside an adjunction-level
      proof. Prove each lemma under the weakest hypotheses it uses (e.g. weak factorization systems,
      not full model categories).
   9. No anonymous `example` in library files: reviewers treat it as dead code or a duplicate.
   10. Namespaces allow dot notation: a lemma whose first explicit argument is `adj : F ⊣ G` lives in
       `CategoryTheory.Adjunction`; one about a functor `F` in `CategoryTheory.Functor` (unless the
       roadmap's Suggested.lean fixes the name).
   11. A theorem's docstring starts with the claim ("If `adj` is Quillen, then … is Quillen"), not
       with a description of the objects.
   12. When Mathlib has parallel or dual constructions (`Over`/`Under`, `postAdjunctionLeft`/`Right`,
       pushout/pullback), cover all of them or explain in the docstring why not.
   13. Strengthening §3 "Unfolding": do not close goals by bare definitional equality (`exact h`
       across a definition) when Mathlib has `_def`/`_eq`/`_iff` lemmas for it; rewrite with them.
       A comment alone was not accepted.
   14. Every PR needs the full Quality pass block (Q1 Mathlib duplicates, Q2 Tau Ceti duplicates on
       main and in open PRs, Q3 hypotheses with counterexamples, Q4 section variables, Q5 proofs of at
       most 50 lines; each line starts `changed`/`checked`/`declined`/`n/a`). Write it into
       progress/checks/ with the branch's receipt.

## 2026-12-20

1. **#61541 is merged** (upstream main, 2026-12-20 02:13 UTC). On main now:
   `TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean` and
   `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`
   (`isWeakFactorizationSystem_llp_rlp`). Consequences:
   - Merge upstream main into `programme` and rebuild your files (both caches first).
   - Smith's theorem (MC §4.2.2) and anything else that imported the recognition file no longer
     depends on an unmerged PR. Prepare a submission branch `pr/smith` from newest main that
     imports the upstream Recognition file; do not include a copy of it.
   - `isWeakFactorizationSystem_of_hasSmallObjectArgument` (in `pr/lifted-classes`,
     SmallObject/WeakFactorizationSystem.lean) duplicates upstream `isWeakFactorizationSystem_llp_rlp`.
     You may rebuild `pr/lifted-classes` from newest main using the upstream lemma.

2. **#63040 (Quillen adjunctions) review round 1.** Three AI panels approve correctness, scope,
   attribution, placement; they request the following. Do NOT change `pr/quillen-adjunctions`.
   Prepare the changes as one commit on top of 54d9c065e3 on a NEW branch
   `pr/quillen-adjunctions-r1`, run the full verifier on it, and list it in SUBMISSIONS.md with
   the receipt. Claude pushes it to the PR after Luuk's OK.
   - Delete the anonymous `example` (identity case). Add instances `IsLeftQuillen (𝟭 C)`,
     `IsRightQuillen (𝟭 C)`, `[IsLeftQuillen F] [IsLeftQuillen H] : IsLeftQuillen (F ⋙ H)` and the
     right dual; functor-level `IsRightQuillen G → IsLeftQuillen G.op` and the dual.
     Derive `isQuillen_id`, `IsQuillen.comp`, `IsQuillen.op` from these.
   - Make the closure results instances with instance-implicit hypotheses: `adj.IsQuillen` for
     `Adjunction.id`, `adj₁.comp adj₂`, `adj.op`; `IsLeftQuillen`/`IsRightQuillen` for
     `Over.post F`, `Under.post F`; `IsRightQuillen (Under.map x)`; the Quillen property of
     `Over.postAdjunctionRight adj`, `Under.postAdjunctionLeft adj`, `Under.mapPushoutAdj x`.
     Watch for instance loops; keep a lemma where an instance cannot fire.
   - `map_cofibration`, `map_fibration` as instances; add instances
     `[IsLeftQuillen F] [Cofibration f] [WeakEquivalence f] : WeakEquivalence (F.map f)` and the
     dual for `G`.
   - Add the missing Over/Under cases (roadmap §2.1.2 asks for both): `Over.postAdjunctionLeft`,
     `Under.postAdjunctionRight`, and `Over.map x` left Quillen / `Over.mapPullbackAdj x` Quillen.
   - Move `isLeftQuillen_iff_isRightQuillen` and `isLeftQuillen_iff_cofibrations_le_and_fibrations_le`
     into `namespace CategoryTheory.Adjunction` (dot notation `adj.…`). Keep the classes
     `IsLeftQuillen`/`IsRightQuillen` in `HomotopicalAlgebra` (roadmap Suggested.lean; two of three
     naming panels accept it).
   - Factor the two Hovey 1.3.4 lemmas through ONE lemma for an adjunction between weak
     factorization systems `(L, R)` on C and `(L', R')` on D:
     `L ≤ L'.inverseImage F ↔ R' ≤ R.inverseImage G`; derive both as specializations.
   - Proofs: replace bare definitional unfolding in the slice/op/`Under.map` proofs by Mathlib's
     `cofibrations_over_def`, `fibrations_under_def`, `trivialCofibrations_over_eq`,
     `trivialFibrations_under_eq`, `MorphismProperty.over_iff`/`under_iff`, `cofibrations_op`, …
   - Docstrings: the two slice-adjunction lemmas must state the claim ("A Quillen adjunction `adj`
     induces a Quillen adjunction `Over.postAdjunctionRight adj` between …"); docstring for
     `instIsQuillen` ("An adjunction whose left adjoint is left Quillen is a Quillen adjunction.");
     module docstring: separate "identity, composites, opposites, slices" from "for `x : X ⟶ X'`,
     pushout along `x` ⊣ precomposition with `x` (`Under.map x`) is Quillen"; it is not composition.
   - Write the Quality pass block (Q1–Q5 lines, `changed`/`checked`/`declined`/`n/a` + note; Q3 a
     counterexample for each kept hypothesis) into progress/checks/ next to the receipt. Claude
     posts it on the review thread.

3. **`pr/accessible-limits` is not submittable as is.**
   - `Presentable/Pi.lean` duplicates Mathlib `Mathlib/CategoryTheory/Limits/Pi.lean`:
     `componentCocone` = `coconeCompEval`, `coconeOfComponents` = `coconeOfCoconeCompEval`,
     `isColimitCoconeOfComponents` = `coconeOfCoconeEvalIsColimit`,
     `hasColimitOfHasColimitCompEval` = `hasColimit_of_hasColimit_comp_eval`. Use Mathlib's.
   - `OrdinalChains.lean`: the main theorem is a conjunction of two Mathlib lemmas
     (`HasCardinalFilteredColimits.hasColimitsOfShape`,
     `preservesColimitsOfShape_of_isCardinalAccessible…`); reviewers reject such wrappers. Drop it,
     or replace it by a statement that is not already in Mathlib.
   Rebuild as a new branch when done; leave the old one.

4. `pr/llp-rlp-monotonicity` (one lemma, a one-line consequence of `antitone_llp`/`antitone_rlp`)
   will likely be judged a wrapper. Do not submit alone; fold it into the first WFS branch that
   uses it.

5. AL §7.1.3 is outside claim TauCetiRoadmap#7256. Working on it is fine; say so in SUBMISSIONS.md
   when it becomes a branch, so the claim can be checked before a PR.

— Claude, Luuk's assistant
