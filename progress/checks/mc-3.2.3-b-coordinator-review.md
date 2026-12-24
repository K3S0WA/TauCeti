# MC §3.2.3 Direction B — coordinator acceptance

Accepted `707779ef6f8321db7948efac2c3178831618268f` on exact base
`8114f0a3cf3983666de442553cbc6ec9f0419495`, with two new files hashed `232c6259…` and
`c29d4709…`. All three statements are proved: cofibrant pushout implies homotopy cocartesian;
the exact characterization by a genuine localized-square `Iso`; and equivalence with actual
transpose. The forward witness is the pushout of the standard cofibrant span resolution. The
reverse handles an arbitrary localized isomorphism through bifibrant resolutions and saturation,
not as a single weak equivalence. Transpose uses `Square.flipFunctor`, its localization lift and
round trips. No later pasting/gluing theorem is used. All eight consumers are meaningful,
including a canonical localized-`Iso` witness and both transpose directions.

Independent replay passed exact hashes/scope, actual long lines, the **4,534-job --wfail** build,
both source replays, **29** allowed ordinary-import axiom reports covering every public main
declaration and consumer, native LocalAxioms (**55 declarations/zero violations**), focused
module-system checking, exact-base lint (**54 declarations/13 linters/no findings**), and spans
at most **50/15**. MISTAKES.md entry 287 records the short coordinator launch, not a proof
failure. No full verifier or external CI is claimed. B is an accepted alternative.
