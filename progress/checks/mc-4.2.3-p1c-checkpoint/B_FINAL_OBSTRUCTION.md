# P1c direction B final verdict — helper results, target not proved

Swarm `smy3igo8d`, final head `c984344e8655b6e21157d83306dee50ff4dbec67` on
`pr/cell-filtered-presentation`, exact base `b25e835fdbc46b6a629f9bb8b8de08bf6a09becc`.

The second report adds coherent strict filtered unions (`StrictObject.union` and
`StrictHom.toUnion`), small-family attaching-map stabilization, and coverage-to-isomorphism and
arrow-colimit comparison results. The member reports a 2,672-job warning-fatal build, nine
warning-fatal source replays and 22 ordinary-import standard-only axiom reports. It explicitly
does not claim Simpson Corollary 8.7.7. The new declarations were not included in the earlier
native LocalAxioms and scoped-lint runs.

The coordinator inspected the exact report, declarations, clean head, cutoff errors and axiom log.
The report was rejected as the assigned target solution, not accepted. `StrictObject.union`
assumes `[IsFiltered α]`; using `IsFiltered.max` for member independence does not construct the
upper bounds required to produce a κ-filtered bounded family from an arbitrary small diagram.
`StrictCutoffTest.lean` also fails because the original and cutoff generators are selected through
incompatible `totalAttachment` reindexing paths. Bottom base change, terminal-cell extension and
the bounded-family induction are absent. Consequently there is no actual κ-filtered exhaustive
family of short cell presentations.

This was the direction's second rejection, so it is dead and the swarm ended exhausted. Direction
A had already stopped at the direct base-extension obstruction. The exact sources, commits, worktree
and safety-bundle ref are preserved; nothing was integrated or published. MC §4.2.3 remains open.
