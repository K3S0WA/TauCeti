# MC §3.2.3 Direction A — coordinator acceptance

Accepted `dd7af077b2fdef1c556992f21bfa81728a7356d2` on exact base
`8114f0a3cf3983666de442553cbc6ec9f0419495`, with two new files hashed
`6543c3276883fe208df085526152ab08939712e3f1ad954de79abaa58fa0a58d` and
`9ca7a607b587279db06379450c91710c1ff1c9f01902c2d1e2459228304cd4d3`.

All three statements are proved with an actual `IsPushout`, four cofibrant objects and four
cofibrations. The resolution direction constructs an actual cofibrant-pushout weak-equivalence
resolution and genuine localized `Iso`. The reverse proves projective cofibrancy of the cofibrant
pushout, then uses fibrant replacement, localized-Hom surjectivity and saturation, not an
assumption that a localized isomorphism is one weak equivalence. Actual `Square.flip` transpose
has round trips and both directions via direct resolution. No later pasting/gluing theorem is
used. All eight consumers, including arbitrary localized-`Iso` transport and initial/transpose
witnesses, are meaningful.

Independent replay passed exact hashes/scope, actual long lines, the **4,534-job --wfail** build,
both source replays, **27** allowed ordinary-import axiom reports, native LocalAxioms (**76
declarations/zero violations**), focused module-system checking, exact-base lint (**75
declarations/13 linters/no findings**), and conservative spans at most **40/16**. MISTAKES.md
entry 287 records the short coordinator launch, not a proof failure. No full verifier or external
CI is claimed. A is selected for integration; B remains an alternative.
