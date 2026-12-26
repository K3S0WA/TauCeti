# `pr/sub-projective-spans-r1` — coordinator acceptance

Exact head `908d6428e525387a6439adece49f2a72310682c4`, over upstream
`8595e2c236b64191c0b6e0b6f8cb527b70c54db9`. The original `pr/sub-projective-spans` remains
unchanged at `8eb159db4aa3ea2392dbb8847a31727a6e5e51af`.

All nine review groups are present. The new neutral module has five arrow and four functor-category
closure instances. `Square C` receives its classes through `Square.arrowArrowEquivalence` and
`ModelCategory.transport`, with `τ₁`–`τ₄` criteria and cofibration/cofibrant characterizations.
General leg helpers replace mirrored proofs; arrow results reduce span trivial cofibrations;
lifting uses `ArrowLatchingData.exists_lift`; latching objects use `pushout.map`; initial maps use
`isIso_of_isInitial`. Latching names, scoped structures, minimal hypotheses, levelwise criteria,
projection lemmas and Cisinski documentation are present.

The no-model consumer confirms factorization with only `[HasPushouts C] [HasFactorization I J]` and
the weak-equivalence/fibration structures with only their respective classes.

Independent exact-head checks:

- Four-file `+1217` scope, hashes, immutable-original check and forbidden/removed scans.
- Four-module `--wfail` build: **2,224 jobs, pass**.
- All four warning-fatal source replays and three ordinary-import consumers: pass.
- Eight principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **220 declarations, zero violations**.
- Exact-base scoped lint: **220 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`; member's declaration scan reports no block over 45 lines.

The review swarm ended solved with both repairs accepted. No full verifier, external CI, push,
PR, issue or comment is claimed. Claude will push this branch to TauCeti#70398.
