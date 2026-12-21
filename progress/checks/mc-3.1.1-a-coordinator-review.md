# Coordinator review — ModelCategories §3.1.1, Direction A

Accepted locally on 2026-12-21 as a complete definition-and-invariance proof and selected for
delivery. Branch `pr/homotopy-colimit`, commit `fdccdaf03129cf462c0f59cd81d43951c346072c`, base
`c3f54c2e8b4c61f172fb7429e824067a355e3128`, final tree
`edf01b9279217e6b5bf15a37173bd816329f8fdb`. The two new modules are the 317-line
`HomotopyColimits.lean` and 65-line named consumer. Main SHA-256 is
`584e61a795cbcba45a1d3ebbd402a3df079f559a8554fbf2b1426b8609b004f5`; consumer SHA-256 is
`c0ce666101e90ab234ed487c898b68b34f79273e7d7bdb5b2bd631a115214204`.

`homotopyConst` is the actual `Localization.lift` of `const ⋙ LJ`, with `homotopyConstFac`.
The cocone/cone legs and Hom maps match the exact universal properties, requiring bijectivity for
every object of the localization. `homotopyConstTransportIso` is built by `liftNatIso`, with
explicit component formulas and exact Hom transport squares. The two transport theorems and iff
statements prove independence for arbitrary `L₁`, `L₂` and `LJ₁`, `LJ₂`. `desc`/`lift`
specifications construct actual maps. No additional model-category, accessibility, global-(co)limit
or smallness premise beyond `SmallCategory J` appears.

Independent hash-pinned warning-fatal direct and copied main/consumer compilation passed at rc2.
Both selected named builds passed **1396 jobs**. All 16 principal axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh coordinator
artifacts checked both modules, **47 declarations total with zero violations**. Evidence:
`mc-3.1.1-a-coordinator-{replay,consumer,axioms,hashes}.log`.

The isolated full verifier passed all six stages: cache-mathlib 6s, cache-tauceti 11s, build 137s,
test 47s and lint 379s. Receipt `fdccdaf03129-20261221T211447-fr_bafx1`, archived as
`mc-3.1.1-a-full-receipt.json`, has `ok=true`, `complete=true`, `dirty=false`, exact
head/base/files, and correctly checks main with 43 declarations and consumer with 4. All 79,231
modules opted into the module system. This is complete local verification, not external CI.

Before that run, only the completed §2.3.1 full build was removed after archiving both target
artifact sets; see `homotopy-colimit-a-full-verify-cleanup.log`. Its valid receipt and source
remain intact.

B's larger derived/orthogonality API remains a local alternative. A was selected for its shorter
direct definition-and-transport API. The candidates must not be stacked. The public fork API
returned 404 for A, so no public branch, PR or SUBMISSIONS entry is claimed.
