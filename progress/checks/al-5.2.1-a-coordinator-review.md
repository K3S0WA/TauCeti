# AL §5.2.1 Direction A — coordinator acceptance

Accepted `e165e644411e9d40a79567ffa95e7c8fee65bf18` on
`pr/coalgebra-accessible`, based on `8782b72f1a1f16d9e2530f1e14201cc28317304f`.
The exact hashes are `97b84e3c0f64aa2cb74c9e869c6a018c6cfdd79e15370faee30c0711878d9896`
for `CoalgebraAccessible.lean` and
`b4eb0e26b1a0e6d028f3ac462538ce73e0b1a0a0d27fa4a5b19362422d8d8145` for
`JointEquifierAccessible.lean`.

The proof covers endofunctor coalgebras through `Inserter (𝟭 K) T`, copointed coalgebras through
the ordinary counit equifier, and comonad coalgebras through the `Bool` joint equifier. It uses
the existing strict-over-base equivalences. Every case proves κ-accessibility, explicit
λ-chain-colimit existence, exact underlying-object presentability, forgetful κ-filtered
accessibility and forgetful λ-chain preservation. No preservation of presentable objects by `T`
or held AL §3.2.1 dependency is introduced.

The new joint-equifier instances correctly pack to an ordinary equifier and assume only
source-colimit preservation. All three identity-`Type` non-vacuity checks contain accessibility,
chain colimits, a presentable `PUnit` coalgebra and both forgetful-preservation conclusions.

Independent coordinator replay passed actual `long_lines.py`, the named two-module `--wfail`
build, both exact-source warning-fatal replays, **20** principal signature/axiom reports (only
`propext`, `Classical.choice`, `Quot.sound`), native LocalAxioms (**33 declarations/zero
violations**), the focused two-module `isModule` audit, exact-base scoped lint (**32
declarations/13 environment linters/no findings**), and declaration spans at most **38/27**.
The exact two-file TauCeti-only diff is clean.

This is local acceptance, not full verification or external CI. A is selected for integration;
Direction B is being reviewed independently.
