# Accepted obstruction — Simpson Corollary 8.1.7 is false under GCH

Accepted clean head `9dff0d6ae301400ef6b9519cfd9f56e77dc5e523` on
`pr/cardinal-hom-bound`, files `HomBoundCounterexample.lean` and its ordinary-import Checks module.

For every regular `κ`, put `δ = ℵ_(κ.ord + κ.ord)`. Then `cf δ = κ`. Under GCH at `δ`,
König gives `δ < δ^κ`, while `δ^κ ≤ (2^δ)^κ = 2^δ = δ⁺`, so `δ^κ = δ⁺`. Independently,
`(δ⁺)^(κ⁺) = (2^δ)^(κ⁺) = 2^δ = δ⁺`. The two types are respectively `κ⁺`- and `(δ⁺)`-presentable,
and their hom set and proposed bound both have size `δ⁺`. Thus strict `HasCardinalLT` is false.
Global GCH therefore refutes the full existential strict statement for every candidate threshold.

This is a valid obstruction to proving the source statement in ZFC, not a replacement theorem or a
proof of MC §4.2.3. The non-strict inequality `Cardinal.mk (X ⟶ Y) ≤ μ^λ` is not refuted and is
the form actually needed by the lifting argument; it must be proved separately and must not be
silently substituted for Simpson's strict statement.

Independent coordinator replay passed exact head/hashes/scope, actual `long_lines.py`, the
2,572-job `--wfail` build, both warning-fatal replays, native LocalAxioms **10/0**, nine
ordinary-import standard-only axiom reports, focused isModule **2/2**, declaration spans, and
exact-base lint **10 declarations/13 linters/no findings**. The initial relative-consumer-path
failure was corrected to absolute paths; no source changed. No full verifier, external CI, push
or PR is claimed.
