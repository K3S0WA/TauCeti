# GT1.2.08 Direction B — coordinator acceptance after repair

Initial head `bf18dcacefbe18e56a72e2a84f41e057b0aa2c1f` was rejected on scope because it publicly
packaged `ballExteriorSphereDiffeomorph`, an independent GT1.2.04 result. Repaired head
`adee61b2a3c5cf73d523025392c920d73ae1b652` removes that declaration, its application lemma and the
private bijectivity helper entirely. The radial point and radial section now use
`sideBoundaryPoint` and `invFunOn` directly; no renamed or private GT1.2.04 replacement remains.

The repaired candidate on `al/ball-exterior-boundary-sum`, base
`0147d8665127319bb41bc35528494e8f81dd9ced`, changes three modules (1,170 insertions, three
deletions). Source SHA-256 values are
`229c617ad6d66b00612a30c50dd147a4ca1e9390a7c0b5ee09b22a3c86069d16` for `BicollarSide.lean`,
`5e833aa58f4fbdfa9e950982447f041d8514c11ef1b10d4180bceae4fd542974` for `BallExterior.lean`,
and `7c6e4b94f97bbfc279d523896bdf6a959544a45287241f9bae94bcf78a68bf7d` for
`BallExteriorWithBoundary.lean`.

Its two-open-piece atlas, exact intrinsic boundary and actual `C^k` two-summand `Diffeomorph`
remain correct, including both inverse rules, forward formulas, disjointness and non-vacuity.
Independent replay of all three sources against the recursively computed **856-module,
5,136-part** closure passed warning-fatal. The named build passed **10,994 jobs**, the exact
ordinary consumer passed, direct principal axiom reports are allowlisted, and native LocalAxioms
passed **210 declarations, zero violations**. All source hashes and the clean worktree match.

Independent Q5 review of all 64 added declarations found maximum declaration span 49 and maximum
proof measure 44, with nothing over 50. Diff-check, scope, forbidden-construct and reuse checks
pass. B is accepted locally as a valid alternative; A is preferred for delivery because it is
smaller, isolated to one new module and has no multi-commit repair history. This is selected-check
acceptance, not full verification or external CI.
