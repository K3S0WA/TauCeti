# MC §5.1.3 strict-image repair preflight

Source: `claude-notes` `6abcd908ccb30721484e9005538b4375128bf718`, section E.
Run: `smy4hj9mf`, two Kimi members, maximum reasoning, 400 steps each and 720 minutes.
An initial accidental default-size launch `smy4hiir2` was stopped immediately with no accepted
work and replaced by the explicit two-member run.

- Direction A: `pr/induced-generators-strict-r1` in `verify-accessibility-completeness-r3`, base
  `a39d0d243816c2e26d5b405e84101056baf597b4`. Criterion-first repair; original
  `al/induced-generators` remains `b347659008f`.
- Direction B: `al/induced-generators-strict-r1` in `verify-cat-presentability`, base
  `40d1a4dce47ebb254534abecfe06474b5690c1a9`. Recognition salvage; original
  `pr/induced-generators` remains `40d1a4dce47`.

Required generators are `I.strictMap F` and `J.strictMap F` in universe `w`, with
`IsLocallyPresentable.{w} C` and small-object premises at the same universe. Smallness uses
`isSmall_strictMap`; right lifting uses `rlp_strictMap`. The two artificial Arrow-smallness
helpers and all public map-based criteria must be removed. The five inverse-image class
computations and exact acyclicity criterion remain mandatory. A usual-universe large-category
consumer is required, not another universe-inflated theorem.

MC §6.1.3 is not startable until this is accepted. MC §4.2.3 `smy4cckvx` continues. The
section-E path-object API strengthening is a separate small coordinator repair, not MC §6.1.3.
