# CoproductSaturation packaging coordinator review — `smxvy3uyg/m2`

## Outcome

The source/package proposal is accepted for future matching-pin integration, not as a verified
contribution. Both `smxvy3uyg` members were accepted and the swarm is finished. No canonical file,
branch or receipt has been created from this audit.

## Exact candidate and evidence

- Candidate `.ultramath/smxvy3uyg/m2/CoproductSaturation.lean`: 227 lines, 11,171 bytes, maximum
  line length 97, SHA-256 `2620aca2becf214a95ed72d75b3912275855df334128eac46f8534e67313131a`.
- `REVIEW.md`: SHA-256 `6d93754f3dbff57ba812ef91518c16abf620add09a62ba9324f0a6cd2d6988c1`.
- `DECLARATION_OBLIGATIONS.tsv`: SHA-256
  `63b245fd25ebee78bcaf9f66c217786b2f57e77efcd56f62e693f99bd5b5a682`.
- `instance-policy.diff`: SHA-256
  `6c164e1f427fb707cb776a68b67046dc07dc52e810d1562cd25421949a3c718d`.

Coordinator comparison against m1's byte-preserved 227-line source found only two source lines
(217–218) changed. The final class result becomes
`instance (priority := low) isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`;
its existing `HasCoproducts` binder is wrapped onto the next line. The declaration name, binder
order, all instance-implicit mathematical premises, proof body and other 14 declarations are
unchanged. There are no auxiliary public instances, examples, extra assumptions or dependencies.

## Checks and limits

Low priority leaves specialized isomorphism/`llp` and intersection routes before the expensive
generic route. The inspected prerequisite graph has no edge back to coproduct stability; this is
not a compiled loop/performance test. The source-only Set countermodels correctly distinguish the
single initial map from its cobase-change closure, demonstrating the separate transfinite and
cobase premises. Global coproduct minimality and private-order minimality are honestly declined,
not falsely claimed proved.

Q1–Q5 and all fifteen declaration spans were reviewed; the longest proof is 28 lines. The saved
actual PR patches support the ownership comparison: #59149 adds only a specialized isomorphism
instance, #63520 assumes coproduct stability, #63519 concerns specialized object/triangle data,
and #59133 owns a separate small-object dependency. These are actual file inspections following
lexical searches, not proof of arbitrary unsearched semantic absence.

Fresh upstream main is `2dff457a7e804ea7005581a0250ae2bf38c2f644`, and reported toolchain/pins
remain 4.38.0-rc1/59eeb892. Integration must refresh actual main, base, ownership and all PR files
again. It must then elaborate the exact candidate warning-fatally, verify the two computational
`change` commands and terminal-cocone calculation, test generic and specialized instance synthesis
and ordinary consumers, list private/public declarations, and inspect allowed axioms. The clean
TauCeti-only scoped verifier receipt is still required before any submission listing.

No Lean/Lake/build/verifier/cache/install or Smith action was performed during this review.
