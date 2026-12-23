# AL §5.2.1 Direction B — coordinator acceptance

Accepted `3bcee3aeeb831410acee9813276d91a6c54e4017` on
`al/coalgebra-accessible`, based on `8782b72f1a1f16d9e2530f1e14201cc28317304f`.
The sole changed source has SHA-256
`d457d627b35a1f8f63b453337246401250ae5c7074309c9f44b51a9ec9a06978`.

Endofunctor coalgebras use the strict inserter equivalence, copointed coalgebras use the ordinary
counit equifier, and comonad coalgebras use the accepted `Bool` joint equifier packed as an
ordinary equifier. Direct creation arguments supply comonad colimits. Every case proves
κ-accessibility, exact underlying-object presentability, explicit chain-colimit existence and
both forgetful filtered/chain preservation instances, without using held AL §3.2.1.

The identity-`Type` non-vacuity witnesses cover all three categories. `forgetColimitIso` and
`underlying_ι_comp_forgetColimitIso_hom` are a concrete downstream consumer of forgetful
chain-colimit preservation.

Independent coordinator replay passed actual `long_lines.py`, the **2,824-job --wfail** build,
the exact-source warning-fatal replay, all **26** ordinary-import signature/axiom reports (23
using only `propext`, `Classical.choice`, `Quot.sound`, and three axiom-free), native LocalAxioms
(**31 declarations/zero violations**), the focused one-module `isModule` audit, exact-base scoped
lint (**31 declarations/13 environment linters/no findings**), and conservative declaration spans
at most **29** (member doc-boundary maximum 28). The exact one-file TauCeti-only diff is clean.

This is a complete local alternative, not full verification or external CI. A remains selected
and integrated; B is preserved at its exact accepted head and is not stacked. The run ended
solved with both accepted.
