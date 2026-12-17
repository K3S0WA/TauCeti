# Tau Ceti programme queue

Updated: 2026-12-17T12:23:06+00:00

Only Stage 1 is active. Later roadmap targets are deliberately not queued until Stage 2 is
explicitly authorized. States use the programme vocabulary. `in progress` includes code-complete
items awaiting independent statement interpretation or final repository checks.

| Roadmap target | State | Notes |
|---|---|---|
| WFS §1.1.1 | statement checked | `llp_rlp_le_llp_rlp`; direct elaboration and module build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| MC §2.1.1 | statement checked | Both functor classes, adjunction class and all equivalences accepted after referee checks; build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| WFS §2.1.1 | statement checked | Local proof only, **not for submission**: upstream PR #59133 covers this as `hasSmallObjectArgument_of_isSmall`. Build passed; replace by upstream after it lands. |
| WFS §2.1.2 | statement checked | General theorem from `HasSmallObjectArgument`; roadmap form follows from WFS §2.1.1. Build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| MC §4.2.1 | statement checked | Definition/basic lemmas/accessibility theorem and public constructor/eliminator are all statement checked; API commit `9532306a81`; downstream regression and allowed axioms passed. |
| MC §4.2.2 | blocked | Three distinct routes exhausted. Exact residual: derive arbitrary-small-coproduct closure from pushout/transfinite closure; successor-pushout and chain-composite Lean proofs remain incomplete. No central theorem exists. |

## Current checks

Updated: 2026-12-17T10:53:07+00:00

Independent statement-interpretation run `smxresaiq` ended solved with both reports accepted; the
reports are in `progress/checks/`. The five completed targets were pushed separately, with follow-ups
through `801e46bcaec6ccbd09ae97864bbb7ca107f8f09a`.

The corrected isolated verify `jmxrfkj0e` printed **ALL LOCAL CHECKS PASS**. Its complete receipt is
`7d2d391bb5d6-20261217T104246-ogci9svw/receipt.json` in the Tau Ceti verify cache, with precheck,
cache-mathlib, cache-tauceti, build, test and lint all passing. The tested `TauCeti/` tree exactly
matches `programme` at `801e46bc`; the detached bookkeeping commit is `7d2d391bb5`.

Smith run `smxrfwxxq` ended exhausted after 43 minutes without a solution. Its specific remaining
obstacle and conditional helper results are recorded in LOG.md. No Smith declaration will be added to
`TauCeti/`; recovery drafts remain only on `wip`. The MC §4.2.1 API interpretation run accepted both independent readings; API commit `9532306a81`
is pushed. Final isolated verification and the Stage 1 report are the only remaining actions. Earlier failed jobs were infrastructure
setup failures, not mathematical checks; they are superseded by this passing receipt.

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
