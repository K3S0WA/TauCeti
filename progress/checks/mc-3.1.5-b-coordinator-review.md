# MC §3.1.5 Direction B — coordinator acceptance

Accepted `80ce10ee2be236090f4c61c3f6e96f6525084301` from the member's independent
`integration/` checkout, based on `c4d4a5bba25aa047e56d6c2f90dc3b57a8abc3a8`.
The exact hashes are `48288a145735362000158059ef3eeb29b26ff706474e2f5798f4e98fbc83c1ec`
for `DerivedColimitsPreservation.lean` and
`c0eec39be0712d13d719e9d61d106f77e318757b24a7804466fbb737419986b1` for
`DerivedColimitsPreservationConsumer.lean`.

Both composite derived pairs are genuine. `derivedColimitPostcompIso` uses derived-functor
uniqueness and `preservesColimitNatIso` to compare `Lcolim ⋙ LΦ` with
`L(postcomp Φ) ⋙ Lcolim`, with the compatibility equation
`derivedColimitPostcompIso_hom_app_comp`. The proof transports comparison invertibility using
the levelwise postcomposition derived counit and the point derived counit, not A's resolution
square. The target `_hCof'` premise is retained with exact roadmap scope. Identity and concrete
one-object cochain standard-resolution consumers are present.

Independent coordinator replay passed actual `long_lines.py`, the **4,482-job --wfail** build,
both exact-source warning-fatal replays, **15** principal axiom reports (only `propext`,
`Classical.choice`, `Quot.sound`), native LocalAxioms (**23 declarations/zero violations**), the
focused two-module `isModule` audit, exact-base scoped lint (**23 declarations/13 environment
linters/no findings**), and declaration spans at most **50/22**. The exact two-file TauCeti-only
diff is clean.

This is a complete local alternative, not full verification or external CI. A remains selected
and integrated. The accepted commit was imported locally without network access and is preserved
on `al/homotopy-colimit-preservation`; the original alternate worktree is unchanged.
