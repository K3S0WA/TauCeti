# Coordinator replay of WFS §3.2.2 candidates

Source under review: `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean` at
`8f44e190c0f9faadd9671750092aea361e933cc4`. This documents focused replay, not the full verifier.

## Direct named-factorization candidate (`m2`)

Read the candidate `.lean`, `Accessible.patch`, `Downstream.lean`, `REPORT.md` and logs. The exact
Suggested statement is preserved with actual `llpRlpFactorizationData` and its `Z` accessibility.
The proof-local `HasSmallObjectArgument` is derived from the original local-presentability and
smallness premises. The non-empty singleton concrete generator uses the existing named source-local
`emptyToUnitMorphismProperty_isSmall` proof locally. No new global instance, opaque-unfolding hack or
hidden choice was accepted.

The complete candidate was rebuilt in `.scratch/review-smxsvad41-m2` with Lean 4.37.0 via the pinned
wrapper, then `Downstream.lean` elaborated through only
`import TauCeti.CategoryTheory.MorphismProperty.Accessible`. The rebuilt and imported candidate
objects compare identical. Both new declarations print only `propext`, `Classical.choice` and
`Quot.sound`. Output is preserved as `wfs-3.2.2-direct-downstream.log`; the full candidate narrative
is `wfs-3.2.2-direct-proof.md`.

## Existential constructor candidate (`m1`)

Read the candidate, `Accessible.patch`, `Checks.lean`/`.log`, `REPORT.md` and final consistency log.
The source statement is again exact. `IsAccessibleWFS.mk` uses the already public explicit pair of
the same named factorization and its actual middle-functor accessibility. Thus the short existential
proof does not hide a new choice. The source-local smallness declaration is explicitly installed
with a `let`, not exported as another instance.

Independently rebuilt in `.scratch/review-smxsvad41-m1` using the same pinned toolchain/path
procedure. The rebuilt object was installed and `Checks.lean` elaborated with only the ordinary
public module import. Its public concrete Type-w theorem works without any term premises and both
new declarations again print exactly the three permitted axioms. The rebuilt/imported object and
source copies compare identical. Output is `wfs-3.2.2-existential-checks.log`; the report is
`wfs-3.2.2-existential-proof.md`.

Both candidates have unique two-import/two-theorem diffs, <=100-column lines and no
`sorry`/`admit`/new axiom/`native_decide`/`set_option`/`unsafe`/compat alias/meta/`HEq`/`erw`/
`eqToHom`. Patches apply. The first is 240 lines and the accepted canonical candidate is 242 lines;
the only differences are `.of` versus `.mk`, the concrete universe annotation, comments and
module-documentation wording. They were accepted independently only after the replays above.

## Setup failures and corrections

The initial m2 replay accidentally mixed the host system Lean path with the pinned toolchain,
producing an incompatible `Init.olean` header error. That was not a proof failure. The corrected
procedure takes the base with `python3 .skill/tauceti-contribute/scripts/tauceti.py lake env
printenv LEAN_PATH`, then prepends only the scratch overlay. A later invocation also exposed that
`Downstream.lean` had not yet been copied to scratch; the copy was made before repeating it. Neither
candidate source was changed to address these setup mistakes. The same pinned procedure then worked
for both members' candidates. No bare system Lean was used for a proof check.

Free space after both replays: 47 GiB. No full build or full-project pass is asserted here; the
isolated scoped verifier and its receipt are recorded separately.

## Scoped verifier setup

The target source commit is `8f44e190c0f9faadd9671750092aea361e933cc4`; the accepted file is
unchanged there. The first verifier invocation used an entire programme checkout. Its precheck
found 72 progress files and failed before compiling. The exact output is
`wfs-3.2.2-precheck-failed.log`, with `wfs-3.2.2-precheck-failed-receipt.json`. No passing result
was inferred from it.

A fresh verification history at upstream `29f3df25f8ea` was then created. It was corrected from an
initial one-file reduction because four accepted direct dependencies are absent upstream. The final
five-file closure is:

- `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`;
- `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`;
- `TauCeti/CategoryTheory/SmallObject/WeakFactorizationSystem.lean`;
- `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean`;
- `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean`.

Every file is byte-identical to the accepted programme source. The only other imports are Mathlib,
so these five files are the complete direct Tau Ceti closure (1,076 lines, below the PR cap).
Isolated head `89e0ec11fbd16bb2d4f4ed300de0c34d296f0412` has one-file parent
`efc05a1b330d1ed7a83830193c5999680657e2c3`, whose parent is upstream `29f3df25f8ea`.

Before this run, `lake exe cache get` reported no Mathlib downloads and 9,211 already decompressed
files; the Tau Ceti cache walk reported zero downloads/two lookups, available incremental artifacts
and 47 GiB free. Those exact logs are `wfs-3.2.2-cache-mathlib.log` and
`wfs-3.2.2-cache-tauceti.log`. The background scoped verifier is job `jmxsw8rau`; its results and
receipt are copied independently when it ends.

## Completed receipt

`jmxsw8rau` exited 0 with **ALL LOCAL CHECKS PASS**. Lint passed in 195 seconds, in addition to the
49-second build and 39-second test. The final `local-axioms` scope is five modules and 147 compiled
declarations with zero violations. `local-sources` passed, and all 73,806 module-system files opted
in. The receipt files are `wfs-3.2.2-receipt.json` and `wfs-3.2.2-verify.log`. The JSON was parsed
independently: `ok:true`, `complete:true`, `dirty:false`, correct base/head and the exact five-file
list. The files in that receipt list still compare byte-identically with the programme sources.
This closes WFS §3.2.2 as statement checked locally, without implying external CI review.
