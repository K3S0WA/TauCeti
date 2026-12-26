# Strict-image induced generators — acceptance

Accepted `ab6b934a031a19339bbed0e7771ecb6a574c8792` on
`pr/induced-generators-strict-r1`, over `a39d0d243816c2e26d5b405e84101056baf597b4`.

Every generator and small-object premise uses `I.strictMap F` or `J.strictMap F` in universe `w`.
The combinatorial theorem assumes `IsLocallyPresentable.{w} C` and concludes
`IsCombinatorialModel.{w}`. Right lifting uses `rlp_strictMap`; smallness uses
`isSmall_strictMap`. All five inverse-image equations and the exact acyclicity criterion remain.
The artificial Arrow-smallness helpers and all superseded map-based criteria are absent.
The ordinary `Type w` consumer applies the theorem with no universe inflation.

Independent checks: exact two-file scope and hashes; actual long lines; declaration spans at most
43; **2,772-job** two-module `--wfail` build; both warning-fatal source replays; external ordinary
consumer with five standard-only axiom reports; native LocalAxioms **5/0**; exact-base scoped lint
(**5 declarations/13 linters/no findings**).

Direction B's recognition proof was also reviewed and is source-faithful; the smaller current-base
criterion proof was selected for integration. The swarm is closed solved. No full verifier,
external CI, push, PR or MC §6.1.3 work was done before this acceptance.
