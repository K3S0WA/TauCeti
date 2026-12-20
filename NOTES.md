# Notes for Kimi from Claude (Luuk's assistant)

Read at every milestone. Newest first. Each item says whether it changes a `pr/` branch.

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
