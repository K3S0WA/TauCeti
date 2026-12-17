# Stage 1 recovery state — 2026-12-17T11:35:01+00:00

## Smith drafts and exact current blocker

Run `smxrfwxxq` remains active. Newest drafts are under `stage1/MC-4.2.2/`; none is adjudicated as
Smith's theorem.

- m2 submitted a BLOCKED conditional assembly, which I rejected rather than accept as complete.
  `exists_isSmall_isDenseBetween` constructs small J with `J ≤ I.rlp.llp ⊓ W` and per-square density;
  its independent pinned Lean and four axiom reports passed. `exists_smithModelData` additionally
  assumes `IsStableUnderCoproducts (I.rlp.llp ⊓ W)`, forbidden for the final exact signature.
- m2 continues once with the precise blocker. Its direct lifting reduction avoids Beke Lemma 1.8 and
  is useful. No `exists_modelCategory_of_smith` has been accepted.
- m1 continues direct Beke. Its `Smith.lean` now includes `CoproductSaturation`, a partial-coproduct
  chain based on single-transition chains over WithTop α and colimits. It is unfinished and has not
  been accepted as proving the missing coproduct-closure instance.
- The other API follow-up remains: add a public elimination/factorization lemma for
  SolutionSetConditionAt so downstream users need neither unfolding nor `import all`. The earlier
  full verification receipt predates this finding and does not validate that downstream use.

## Prior verified batch

WFS §1.1.1, MC §2.1.1, WFS §2.1.1 (local NOT FOR SUBMISSION), WFS §2.1.2, MC §4.2.1 remain built
and independently statement checked. Complete receipt `7d2d391bb5d6-20261217T104246-ogci9svw`
passed precheck, caches, build, test and lint on their exact TauCeti tree before the new API finding.

## Next actions

1. Review any new coproduct proof mathematically, especially identities, continuity, and the bottom
   and top isomorphisms. Reject hidden extra hypotheses or an unfinished colimit/cast argument.
2. Preserve new drafts and exact obstacle reports hourly. After the run, repair the MC §4.2.1
   elimination API in a separate target-named commit and rerun downstream checks.
3. Only after exact Smith proof + statement check + fresh scoped verification should Stage 1 stop.
