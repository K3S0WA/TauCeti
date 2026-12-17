# Tau Ceti programme queue

Updated: 2026-12-17T12:33:37+00:00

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

## Stage 1 complete — 2026-12-17T12:33:37+00:00

The final report is `progress/REPORT_STAGE_1.md`. Five targets are proved and independently statement
checked; Smith is blocked as documented. Final isolated verifier `jmxrj7jeh` printed ALL LOCAL
CHECKS PASS (receipt `7fa7f5625be3-20261217T122438-q922tue3/receipt.json`) after the MC §4.2.1 API repair. Precheck, caches, build, test,
lint, module-system, local-source and 55-declaration axiom checks passed. The tested `TauCeti/` tree
exactly matches `programme` at `ee5507a78c`.

No runs or background jobs are active. The report and recovery files are being pushed, then every
reminder will be cancelled. Stage 2 has not begun. WFS §2.1.1 remains a local duplicate that is not
for submission and must be replaced by upstream PR #59133 when it lands.

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
