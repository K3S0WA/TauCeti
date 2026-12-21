# ModelCategories §3.2.1 Direction B — acceptance and delivery review

The repaired m2 proof at `ed9d145e5e0a594087ed47813616af27f7909d94` was independently accepted:
five copied modules and the selected build passed 2222 jobs, the official native checker passed 189
declarations with zero violations, all 12 principal axiom reports used only the standard allowlist,
and the maximum Q5 declaration span was 46 lines. Its new left/right lifting and factorization
helpers preserve the original statements and latching orientation.

Delivery review then found that `Consumers.lean` consisted solely of anonymous examples, contrary
to the current no-anonymous-example programme rule. Rather than add duplicate public wrappers or
unsafe global instances, commit `c2a72713d06bf8be144eace20faf47026b835320` removes only that
example-only module. The umbrella exports all three structures and both requested characterizations;
the same consumer is retained and compiled as coordinator evidence outside `TauCeti/`. Arrow, Span,
Square and the umbrella are byte-identical to the accepted mathematical source.

Final delivery source SHA-256:

- Projective umbrella `7c0dd2e7403cdc8fd3b780f48ac942381a43a6dd1fa821ae357fd4e748578e1e`;
- Arrow `3a96c95e53b3728b480ceeada0dd7d12df0f448aaa5095ba9cafb977859e012a`;
- Span `480f22563e6739fca31f127ce0dc9d938d440682f1a72033bde2c823de0d3b09`;
- Square `4447e27528edfca647926d8901878e094f538a6049b46d8acb3f6fd70e0a7be9`.

Fresh four-module replay, the ordinary public-import consumer and the selected **2220-job** build
all passed. Native checking again passed **189 declarations, zero violations**, all 12 axiom reports
stayed within the allowlist, and the coordinator Q5 audit found a maximum of **45 lines**.

The isolated full verifier on the exact four-file head passed all six stages: cache-mathlib 7s,
cache-tauceti 10s, build 134s, test 47s, lint 184s. Receipt
`c2a72713d06b-20261221T230422-fdso66ll` is `ok=true`, `complete=true`, `dirty=false`, names exactly
these four modules, audits 189 declarations with zero violations, and records 79,233 module opt-ins.
This is complete local verification, not external CI or review. See `mc-3.2.1-b-full-receipt.json`
and `mc-3.2.1-b-full-verify.log`.
