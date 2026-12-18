# WFS §5.1.2 coordinator record

Position: ModelCategoryTheory / WeakFactorizationSystems / §5.1.2, one realization clause about two retract classes. Checked 2026-12-18T16:44Z. It is not §5.2.3.

## Accepted construction

- `awfs-underlying-classes`: original hash `f41033b46ce4b5ca59fb7c0df4825dc6b158e292aea2a13a3ad10c9c6ac1abc4`, independently rebuilt with four real dependencies, public consumer `7539e411...`, 20 permitted axiom reports. Canonical initial commit `16e28d0f3c`.
- `awfs-realization-computations`: original hash `422babfbeb9840dbf69fb4bf94e86504890a01abb1bcc47962f6becba664620a`, rebuilt against current canonical identity/underlying sources, public consumer `23fdb1c5...`, 13 permitted axiom reports. Canonical initial commit `2afb30b6cb`.
- Scoped lint required exactly three `[simp]` removals (no declaration/proof deletion) at `d014712a04`: `realizedData_fac_app`, `boolUnit_realizedData_Z_obj`, and `boolUnit_realizedData_i_app`. Final hashes: underlying `512747c0538da0a177d979cb9047439fbdb956306de1bce7bc7851a3dc29d5ca`, checks `7a46b146c3ff55ad3b03722268845242f890e91504532a55b2dc1a34908e2245`. All 20+13 axiom reports and both ordinary consumers were replayed after correction.

Exact source: retracts of arrows carrying comonad coalgebras and monad algebras form a weak factorization system realized by the given factorization, needing only §3.1.2 and §5.1.1. `leftClass`/`rightClass` retain `Nonempty (RetractArrow f carrier.hom)`; `coalgebraRetract` and `algebraRetract` orient the counit/unit retractions correctly; cofree/free objects give factor-specific structures. Named `realizedData` retains `A.fact.Z/i/p/fac`. No global WFS, local-presentability, cardinal, accessibility, generation, or §3.3.2 premise appears.

Concrete checks identify left=isomorphisms and right=top for identity-left AWFS. Bool identity is left, Bool→PUnit is right but not left, with explicit function evaluations. Negative membership follows from injectivity of a hypothetical isomorphism and `Bool.false_ne_true`, not a conditional or opaque class assertion.

## Independent mathematical interpretations

`smxt6zgg8`, two Kimi/80 steps/120 min, both ended solved after coordinator replay.

- [Interpretation A](wfs-5.1.2-interpretation-A.md): source retractions, cofree/free directions, named factorization, unconditional WFS; eight independent allowed-axiom reports.
- [Interpretation B](wfs-5.1.2-interpretation-B.md): nonvacuity and hypothesis audit; twelve permitted reports. Its `mislabelledIdentityAWFS` counterexample proves the derived leftClass is not always stored `L`, by retyping identity-left data with a top enclosing class while retaining exactly the same underlying classes. This rules out the superficially stronger but false `leftClass A = L` reading.

## Verification receipt

The [first failed receipt](wfs-5.1.2-lint-failed-receipt.json) is `6010fb598fe6-20261218T163219-4b4nmof6`, with the three simpNF findings preserved in `wfs-5.1.2-lint-failed.log`; it passed build/test/axioms but is not counted as a pass.

The [complete receipt](wfs-5.1.2-receipt.json) is `00adaae8d9f8-20261218T163904-cg7kuz1t`: head `00adaae8d9f8239a423ea5671964d86125dd8b24`, base `7c1dc625ec854d7320fc94edbe033635cfcdffe3`, clean/detached repository `verify-products-factorization`, all six steps passing, 12 byte-identical TauCeti files/2859 lines under the 3000-line cap, 568 declarations, zero violations, 73,932 module-system declarations; build 49s/test 38s/lint 187s. [Full log](wfs-5.1.2-verify.log).

Current upstream was checked immediately before this isolated branch at the live Git ref and remains `7c1dc625ec`. No external CI result claimed. §5.1.1 was pushed in programme record `3124d2be25`; the accepted source after that push and this target's record update are separately committed and must not be confused with remote programme state until pushed.
