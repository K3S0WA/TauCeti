# Coordinator review — ModelCategories §1.2.2, Direction B

## Result and exact candidate

Accepted locally on 2026-12-21 as a complete opposite-transport proof and selected for delivery.
Branch `al/bifibrant-derivability`, commit `16a6b133b39377bd2e63f9dc2c5f7837c784a710`, base
`08f33bc6416fc0dd0d21d5d737bf199d45341239`, final tree
`0d4c001a9ba22caab544d2a91facb7b792fde3ff`. One new 154-line
`TauCeti/AlgebraicTopology/ModelCategory/DerivabilityStructureBifibrant.lean`; source SHA-256
`d289b01a76083037aed38bd44ae98b96e126a2124ae060a7306a52e1aed655bd`, consumer SHA-256
`52450d05b35a0f86018e9cd1e44df8f9f197cb2fd05751b25fa991e66a1a14fe`. The worktree was clean.

## Statement and proof audit

The public surface is exactly the two named class-valued instances:
`isRightDerivabilityStructure_ιCofibrantObjectLocalizerMorphism` and
`isLeftDerivabilityStructure_ιFibrantObjectLocalizerMorphism`, with only the category and
model-category instances.

The right instance uses `IsRightDerivabilityStructure.mk'`. Connectedness joins every right
resolution to the chosen bifibrant resolution by a lift of its trivial cofibration against the
terminal fibration of the other resolution; `bifibrantResolutionMap` supplies arrow resolutions.
The left instance genuinely uses `isLeftDerivabilityStructure_iff_op` and
`isRightDerivabilityStructure_of_equivalences`. Explicit equivalences identify
`BifibrantObject Cᵒᵖ ≌ (BifibrantObject C)ᵒᵖ` and
`CofibrantObject Cᵒᵖ ≌ (FibrantObject C)ᵒᵖ`. Their induced weak-equivalence conditions and the
transport square are definitional (`Iso.refl _`), so the result is exactly the required fibrant
inclusion. No additional resolution, connectedness or model-structure premise appears, and the
scaffolding is private rather than new global resolution instances.

## Independent checks and complete receipt

At the rc2 pin, independent hash-pinned warning-fatal replay, copied main-module compilation and
ordinary public consumer passed. Selected named build passed **1920 jobs**. Both principal axiom
reports contain only `propext`, `Classical.choice`, `Quot.sound`. The official native checker on
fresh coordinator artifacts passed **27 compiled declarations, zero violations**. Evidence:
`mc-1.2.2-b-coordinator-{replay,consumer,axioms,hashes}.log`.

The isolated full verifier passed all six stages: cache-mathlib 7s, cache-tauceti 9s, build 155s,
test 49s and lint 383s. Receipt `16a6b133b393-20261221T194358-armhhc7r`, archived as
`mc-1.2.2-b-full-receipt.json`, has `ok=true`, `complete=true`, `dirty=false`, the exact
head/base/file, 27 declarations/zero violations and 79,065 module opt-ins. This is complete local
verification, not external CI.

Before that isolated run, only the completed §1.2.1 full build was removed after archiving both
target artifact sets; see `mc-1.2.2-b-isolated-verify-cleanup.log`. The valid §1.2.1 receipt and
source remain intact.

A's direct constructor proof remains a local alternative. B was selected for its two-name public
API and genuine duality, avoiding A's additional global resolution instances. The same-path
candidates must not be stacked. The public fork API returned 404 for B, so no public branch, PR or
SUBMISSIONS entry is claimed.
