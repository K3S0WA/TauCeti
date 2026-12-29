# TauCeti#70405 round-4 repair — coordinator acceptance

Accepted exact head: `560981e9a53ad98869f21aa9364673ce2fdfa49c` on `pr/sub-ball-exterior-r4`.
Parent merge: `30634b9e6b4e80daad594075a38d2149f9b7f730`; exact upstream verification base:
`b6b2d08d64b6f2d9b41875c56f4695859492ee98`. Ultramath `smy826cd1` ended solved.

All eight findings are implemented. `openBall` and its lemmas are gone, the radial API uses
`ballOpens`, and `Opens.lean` is byte-identical to upstream main. The general
`SmoothEmbedding.isOpenEmbedding` has the same equal-finrank, boundaryless-manifold and `1 ≤ n`
hypotheses as `isLocalDiffeomorph`. One private lemma proves the radial norm is below one exactly
when time is negative and is used in the exterior-preimage proof. Privacy is restored, the Euclidean
identity covers every dimension and smoothness, only nonemptiness retains successor dimension, Log
imports are removed, and both documentation findings are fixed.

## Independent coordinator gate

- Exact parent and upstream scope checks passed: six round-4 files, and six files against upstream
  main (five edits plus inherited `BicollarSide.lean`).
- Warning-fatal scoped module build and all six round-4 direct source replays passed.
- External API and numerical Q3 consumers passed, including smoothness zero, dimension zero for the
  identity, successor-dimension nonemptiness, and explicit numerical counterexamples.
- Nine principal standard-only axiom reports; native LocalAxioms **294 declarations, zero violations**.
- Focused module-system and exact-base scoped lint passed with zero findings.
- All 46 touched declarations were audited; maximum span **22**, every changed line at most 100
  characters. `git diff --check` passed.
- The member's separate 97-module build passed **24,724 jobs**, with scoped module-system **97/97**.

The first coordinator run stopped only on a wrong namespace in the verification-only principal-axiom
file; the corrected rerun passed completely. Evidence:
`.scratch/coordinator-review-ball-r4-560981e9/` and `QUALITY.md` here. Selected lint receipt
`560981e9a53a-20261229T040436-325otvjl` has `complete:false` and is not a full receipt. No full
verifier, external CI, push, PR, issue or comment was performed.
