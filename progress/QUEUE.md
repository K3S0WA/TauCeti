# Tau Ceti programme queue

Updated: 2026-12-18T09:48:28+00:00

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
| Prerequisite: coproduct saturation | statement checked | Both independent interpretations accepted; separate target commit `ce35e5ec7b88`; scoped verification included in `24ba3e577499-20261217T144106-abs3f3mt`. |
| AL §1.1.1 | taken by others | Exact implementation already in `TauCeti/CategoryTheory/ObjectProperty/CardinalInd.lean`, upstream historical c8ce5e1dee (PR #59460). Existing APIs and witness checked; no new target commit. |
| AL §1.1.2 | statement checked | Commit `5b25b34ad1f053c78dcdfdf72f380cb47b55fe04`; two accepted interpretations; ALL LOCAL CHECKS PASS in fresh isolated combined receipt `a42dbf816c85-20261217T161819-hd1kom05`. |
| AL §1.1.3 | statement checked | Target commit `c125075343f8f69e834b7f8a7f491fd732b91251`; latest correction `ac2736f4c0f27ceeeece2698414a226f5bd57f49`. Two independent interpretations accepted. **ALL LOCAL CHECKS PASS** on 12 modules and 301 declarations, receipt `2a0840b22387-20261217T183503-sfbbbyyn`. |
| WFS §2.1.3 | statement checked | Target commit `786e00e1b9688a5cda11afd11758cfe5be1288d7`; latest correction `bff559ca13a6976ca8c1b2c8496534d568aa3d4a`. Canonical `llpRlpFactorizationData`, actual accessible Z and helper module. Two independent interpretations unchanged semantically. **ALL LOCAL CHECKS PASS**, receipt `2a0840b22387-20261217T183503-sfbbbyyn`; optional X⊔Y computation explicitly deferred. |
| WFS §2.1.4 | statement checked | Target `34717bf9936696cdc95558b57506b4ada9bb72b6`; exact κ-accessibility, ∃F, and filtered preservation at aleph0. Two independent interpretations accepted. **ALL LOCAL CHECKS PASS**, receipt `cb1ba7548fd8-20261217T193456-ui9ua1l7` (13 modules, 321 declarations). |
| WFS §3.1.1 | statement checked | Target `89ed5809d1fc2074a2ea1ac40b8c699e03198a01`. Exact `FunctorialFactorizationData.lFun`, `rFun`, `copoint`, `point` with public computational formulas and concrete Bool-to-PUnit range factorization. No extra WFS/accessibility/size hypotheses. Both independent interpretations accepted in `smxs083oh`; misleading "nontrivial" range prose corrected before commit. Canonical modules build. ALL LOCAL CHECKS PASS in receipt `b0a9dfccaf51-20261217T204348-gf2ke8eo`: 14 modules, 358 declarations, zero axiom violations. |
| WFS §3.1.2 | statement checked | Target `57c6e220d009106ec54a5d50f4bcdd6e5390849f`, both independent interpretations accepted. Correct GKR retract-class equivalence and class-identified enclosing-class form; broad unqualified `IsWFS L R` refuted. Focused build, scoped lint and 220 axiom checks pass. Broader build/module-system gate remains an explicit limitation after upstream artifacts and timeouts; no full passing receipt. |
| WFS §3.2.1 | statement checked | Target `38c25f72eb97dbea96bec167904127cbfce38f76`. Exact local presentability + WFS + existential factorization with actual accessible `Z`; public chosen/ordinary factorization data and named Type 0/Bool witnesses. Both implementations and both independent semantic interpretations accepted; second candidate lint replay fixed. Newest upstream `29f3df25` merged (`acb70d630f`), both caches fetched. **ALL LOCAL CHECKS PASS**, complete receipt `668a9cde9c30-20261218T094234-7bftz29w`: one module, 29 declarations, zero violations, 47 GiB free. Next: WFS §3.2.2. |
| AL §1.2.1 | statement checked | Target `49d708d3d2efe40901ee965ab68862c0e32b1e82`. Exact single/indexed component-equality carriers and membership APIs, with identity and actual fixed-point witnesses. Two independent interpretations accepted. Same complete receipt `cb1ba7548fd8-20261217T193456-ui9ua1l7`: all checks pass. |
| AL §1.2.2 | statement checked | Target `7f317b9c9b2453e06985f50996d28e87b46d0d3a`. Repleteness, colimit closure with F preservation and limit closure with G preservation, plus canonical shape instances. Exact co/cone inputs; no global colimit/limit or accessibility assumption. Fixed-point example and explicit nonempty binary/one-object Q3 countermodels checked. Both independent interpretations accepted in `smxs083oh`; Canonical modules build. Same passing receipt `b0a9dfccaf51-20261217T204348-gf2ke8eo`: 14 modules, 358 declarations, zero axiom violations. |
| AL §5.1.1 | statement checked | Target `457d9a78c75780938bbf0854deb9d58b532e7e60`. Two explicit categorical equivalences over the base with named functors, unit/counit data, full computation API and Boolean-negation witnesses; coalgebra symmetries exact. Both independent interpretations accepted in `smxs26714`. Isolated four-file current-main verifier: ALL LOCAL CHECKS PASS, receipt `4d56ce861ffd-20261217T213745-2wn2pe0s`, 418 declarations, zero axiom violations. |
| AL §5.1.2 | statement checked | Target `e0f632789d0d880ba4a1551c3b8cbca2278201ea`. Exact pointed/copointed structures and four categorical single/two-pair-equifier equivalences over the base with identity and integer-negation witnesses. Both independent interpretations accepted in `smxs2f6tv`; Q3 writer/dual models checked, source-level Q3 declarations explicitly deferred. Same passing four-file receipt `4d56ce861ffd-20261217T213745-2wn2pe0s`: 418 declarations, zero axiom violations. |
| MC §2.1.2 | statement checked | Commit `26ed3195676698c40588968314c51709b69d9d61`; two accepted interpretations; ALL LOCAL CHECKS PASS in receipt `a42dbf816c85-20261217T161819-hd1kom05`; 52 Quillen declarations axiom checked. |
| MC §4.2.2 | statement checked | Both independent interpretations accepted; named structure, all class lemmas and exact corollary build and pass downstream checks. Final scoped verification passed (`24ba3e577499-20261217T144106-abs3f3mt`). |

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
