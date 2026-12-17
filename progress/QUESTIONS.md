# Decisions for human review

Updated: 2026-12-17T10:02:10+00:00

1. **Known small-object duplication.** The programme explicitly requires a local WFS §2.1.1 proof
   despite open upstream PR #59133. It will be isolated and logged `not for submission`; no attempt
   will be made to submit or supersede that PR.
2. **Quillen adjunction name and shape.** The README requires a class on a term `adj : F ⊣ G`, while
   `Suggested.lean` supplies only `IsLeftQuillen` and `IsRightQuillen`. We will choose the smallest
   API consistent with the README, document the exact choice in LOG.md, and expose both stated
   equivalent formulations rather than silently omitting the adjunction class.
3. **Scope of MC §4.2.1 basic lemmas.** We interpret this as the solution-set definition, lemmas
   needed to use it without unfolding, and the README's accessible/accessibly embedded proposition,
   not unrelated later Smith machinery. Any missing prerequisite will be recorded rather than
   circumvented by strengthening hypotheses.
4. **No steering branch.** No `steering` branch was listed on the connected fork at setup. This will
   be checked again at milestones.
