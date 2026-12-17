# Decisions for human review

Updated: 2026-12-17T18:00:00+00:00

1. **Known small-object duplication.** As instructed, a local WFS §2.1.1 proof exists despite open
   upstream PR #59133. The file is logged `not for submission`; it must be replaced by the upstream
   version after that theorem reaches upstream `main`. No attempt was made to submit or supersede it.
2. **Quillen adjunction name and shape.** The chosen class is `CategoryTheory.Adjunction.IsQuillen adj`,
   with the sole field `IsLeftQuillen F`, so `adj.IsQuillen` works as required. Both equivalent forms
   are proved. Projection lemmas are deliberately not global instances: the scoped build proved Lean
   cannot infer the other functor and adjunction term from output `IsLeftQuillen F` or
   `IsRightQuillen G`; consumers explicitly install those returned instances.
3. **Scope of MC §4.2.1 basic lemmas.** The implemented scope is the exact solution-set definition,
   source-antitonicity, a small-class constructor, and the README's accessible/accessibly embedded
   proposition. A proposed generic arrow-property abbreviation was removed rather than misplaced in
   this special file. Neither `I` nor `W` is assumed small in the accessibility theorem. The Q3 point
   for dropping smallness only in the elementary `solutionSetConditionAt_of_isSmall` convenience
   theorem remains `declined`: no counterexample has been constructed, and none is claimed.
4. **No steering branch.** No `steering` branch was listed at setup or at the statement-check
   milestone. Check again at later milestones.

5. **MC §4.2.1 module-system API (resolved).** The `of`/`exists_solutionSet` API was accepted by
   two independent interpreters, compiled downstream without `import all`, and committed as
   `9532306a81`. This was an API repair only, not a mathematical statement change.
6. **Smith blocked at Stage 1 (resolved in Stage 2).**  The named Smith construction, all five
   model-class identifications, fibration formula and exact existence corollary were later completed.
   Coproduct saturation was proved by the monotone-step chain route, rather than the discarded
   Stage 1 chain. Independent interpretations and scoped receipt
   `24ba3e577499-20261217T144106-abs3f3mt` verified the corrected result. This is not a live blocker. No counterexample to the roadmap was found. Blocking is a formalization
   resource/obstacle record: arbitrary coproduct closure and successor-chain composition remained
   unproved after three distinct routes. The exact evidence is on `wip`; no Smith statement was
   weakened and no conditional model structure was promoted to the target.

7. **Final verification (resolved).** Complete final receipt `7fa7f5625be3-20261217T122438-q922tue3/receipt.json`
   passed after the MC §4.2.1 API repair. The standalone Stage 1 report discusses all remaining
   blocked/deferred items, including examples not formalized. No steering branch appeared at any
   milestone, and no open decision needs to block this report. Stage 2 remains unauthorized.
