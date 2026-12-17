# Tau Ceti programme queue

Updated: 2026-12-17T15:08:18+00:00

Stage 2 continues; Smith final verification passed at 2026-12-17T14:50:58+00:00. Rules are in progress/RULES.md and the mistake
ledger is in progress/MISTAKES.md. States use the programme vocabulary. `in progress` includes
code-complete items awaiting independent statement interpretation or final repository checks.

| Roadmap target | State | Notes |
|---|---|---|
| WFS §1.1.1 | statement checked | `llp_rlp_le_llp_rlp`; direct elaboration and module build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| MC §2.1.1 | statement checked | Both functor classes, adjunction class and all equivalences accepted after referee checks; build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| WFS §2.1.1 | statement checked | Local proof only, **not for submission**: upstream PR #59133 covers this as `hasSmallObjectArgument_of_isSmall`. Build passed; replace by upstream after it lands. |
| WFS §2.1.2 | statement checked | General theorem from `HasSmallObjectArgument`; roadmap form follows from WFS §2.1.1. Build passed; ALL LOCAL CHECKS PASS (isolated verify 7d2d391bb5). |
| MC §4.2.1 | statement checked | Definition/basic lemmas/accessibility theorem and public constructor/eliminator are all statement checked; API commit `9532306a81`; downstream regression and allowed axioms passed. |
| Prerequisite: coproduct saturation | proved | Both independent interpretations accepted; final separate target commit next, then scoped verification. |
| AL §1.1.1 | taken by others | Exact implementation already in `TauCeti/CategoryTheory/ObjectProperty/CardinalInd.lean`, upstream historical c8ce5e1dee (PR #59460). Existing APIs and witness checked; no new target commit. |
| AL §1.1.2 | in progress | Integrated `OrdinalChains.lean` now builds after adding mathematical-only module documentation; correct 2-member independent interpretation active. |
| WFS §2.1.3 | in progress | Current run `smxrof9ox` ended without theorem: an unsolved naturality proof in `cellCoproductIso`. One formulation only; not marked blocked; alternate API construction/definition needed. |
| MC §2.1.2 | in progress | All seven clause groups accepted and appended to canonical Quillen.lean with proper imports/public API; integrated build passes. Correct 2-member interpretation active. |
| MC §4.2.2 | proved | Both independent interpretations accepted; named structure, all class lemmas and exact corollary build and pass downstream checks. Final scoped verification passed (`24ba3e577499-20261217T144106-abs3f3mt`). |

## Stage 2 start — 2026-12-17T14:04:26+00:00

The final report is `progress/REPORT_STAGE_1.md`. Five targets are proved and independently statement
checked; Smith is blocked as documented. Final isolated verifier `jmxrj7jeh` printed ALL LOCAL
CHECKS PASS (receipt `7fa7f5625be3-20261217T122438-q922tue3/receipt.json`) after the MC §4.2.1 API repair. Precheck, caches, build, test,
lint, module-system, local-source and 55-declaration axiom checks passed. The tested `TauCeti/` tree
exactly matches `programme` at `ee5507a78c`.

Stage 2 has begun with MC §4.2.2 first. RULES.md and MISTAKES.md are committed. Reminders are being
renewed. After Smith, follow Roadmap A in dependency order; Roadmap B fills queue gaps. WFS §2.1.1
remains a local duplicate that is not for submission and must be replaced by upstream PR #59133 when
it lands.

External checks at setup: current upstream `main` searched locally; public upstream PR search found
#59133 for the small-object result and no result for the proposed Quillen/Smith declaration names;
public TauCetiRoadmap open-Intention search for `ModelCategoryTheory` returned no issues.
