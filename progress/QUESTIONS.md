# Decisions for human review

Updated: 2026-12-17T10:27:06+00:00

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
