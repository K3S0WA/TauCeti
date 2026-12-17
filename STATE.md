# Stage 1 recovery state — 2026-12-17T12:07:59+00:00

## Active and ended Smith routes

Run `smxrfwxxq` remains active only in m1. Files under `stage1/MC-4.2.2/` are recovery drafts.

- m1 (`m1/Smith.lean`, 498 lines at backup) continues direct Beke and is proving
  `isPushoutChainMapSucc`, followed by identification of the chain's transfinite composite.
- m2's continuation ended without a solution; d3 is abandoned. Its `Smith.lean` (561 lines) has a
  compiled continuous CoproductSaturation chain and Sigma.mapIso bottom/top isomorphisms. The exact
  remaining steps are successor IsPushout and Sigma.map/transfinite-composition identification.
- The older rejected conditional assembly is embedded in m2's file and is NOT proof of Smith.
  Its only additional hypothesis is still `IsStableUnderCoproducts (I.rlp.llp ⊓ W)`.
- SolutionSetConditionAt still needs its public elimination/factorization API in a separate later
  commit; member files currently use `import all` only as a temporary module-system workaround.

## Prior checks and next actions

The five prerequisite targets remain statement checked and covered by complete receipt
`7d2d391bb5d6-20261217T104246-ogci9svw`; that receipt does not cover the new Smith/API work.

1. Read both chain implementations before reusing them: m2 documents what compiled, but neither
   member completed the successor pushout and final transfinite identification.
2. Check identities, continuity, bottom/top universal properties, and coproduct indexing explicitly.
3. Keep hourly backups. Do not edit old prerequisite modules while m1 is active. Only after exact
   Smith acceptance, statement checking, API repair and fresh verification should Stage 1 finish.
