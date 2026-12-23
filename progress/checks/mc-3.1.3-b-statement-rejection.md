# MC §3.1.3 Direction B — statement-strength rejection

Reviewed `2c201aa7a6331f249f5dbd666cd6aa38ac2a2008` on
`al/homotopy-derived-colimit`, based on `9cc09120631fca1823b2744d0dd5daeb1b6d854c`.

The mates/unit-compatibility argument and concrete derived-adjunction consumer are otherwise
sound, and the member reports successful build, replay, lint, axiom and span checks. The blocking
issue is the delivered statement, not the mathematics.

The assigned §3.1.3 target assumes an actual left-derived pair `(Lcolim, α)` for levelwise weak
equivalences. In the submitted generic theorem, `[Lcolim.IsLeftDerivedFunctor α
(W.functorCategory J)]` was deleted in correction commit `2c201aa7a6`. Proving that instance only
inside the concrete consumer does not supply the required generic declaration.

The repair is to keep the stronger generic theorem if useful, but publicly export a roadmap-
strength wrapper carrying the instance (underscore-named, as in Direction A) and prove it by
applying the generic theorem. Re-run exact-base lint and resubmit with that wrapper. This is a
statement/hypothesis rejection, not a counterexample to the mate argument.
