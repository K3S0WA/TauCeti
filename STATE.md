# Stage 1 recovery state — 2026-12-17T12:19:06+00:00

## Final Smith status: blocked

Run `smxrfwxxq` ended exhausted after 43m11s. No report or declaration was accepted and no Smith code
exists on `programme`. The final drafts and pinned compiler logs are under `stage1/MC-4.2.2/`:

- m1's `Smith.lean` still fails in `isPushoutChainMapSucc` on `singleMap`/`eqToHom` simplification and
  rewrites, before the final transfinite-composite identification.
- m2's `Smith.lean` fails in `chain_step_comm`; its earlier `exists_smithModelData` compiles only with
  an extra `IsStableUnderCoproducts (I.rlp.llp ⊓ W)` hypothesis forbidden by the roadmap.
- Three routes are exhausted: invalid HTT accessibility strengthening; conditional density/retract
  assembly; and partial-coproduct transfinite chains with unfinished successor/composite arguments.
  Do not mistake any of these recovery files for proofs. No further identical run will be restarted.

## MC §4.2.1 API repair

The original prerequisite remains mathematically statement checked. `SolutionSetConditionAt.of` and
`exists_solutionSet` have now been added so downstream users need no `import all`. The main module
builds with warnings as errors; `DownstreamRegression.lean` separately compiles without import-all
using both constructor and eliminator. Independent interpretation run `smxriyozq` is still active, so
this repair is not yet committed on `programme`.

The earlier complete receipt `7d2d391bb5d6-20261217T104246-ogci9svw` predates both the Smith work and
this API repair. A fresh final verification is still required after the API statement check.

## Next actions

1. Accept the API interpretation only if both readings match the exact per-source witness scopes.
2. Commit/push MC §4.2.1 repair, rebuild in a fresh isolated worktree with no progress/ files, and
   record precheck/cache/build/test/lint results.
3. Push all recovery files, finish `progress/REPORT_STAGE_1.md`, cancel every reminder, and stop
   before Stage 2. WFS §2.1.1 remains local not for submission and must later be replaced by upstream.
