# GT1.3.1.02 Direction B — first Q5 rejection

Candidate `e14f7cd8142a09bea5acabfa3088a0915bcd3f54` on `al/excellent-triad` adds
`Morse/Interior.lean` (120 lines) and `Morse/Triad/Existence.lean` (519 lines). Source hashes are
`7d2c78f494d3bae9d3d1740d7251f0b59fd5acebe29b0a4f192af032f4d5ecdc` and
`d479281ab8c094c2cd02cc6a52668cc88066be373e50e070087bf303499b5b82`.

Independent replay passed both copied modules with warnings fatal, the **12,124-job** named build,
and the ordinary public-import consumer for the general/empty/finite cases. Official native
LocalAxioms checking passed **40 compiled declarations, zero violations**. Principal axiom reports
contain only propext/Classical.choice/Quot.sound. The explicit seed, compact-supported interior
approximation, support-controlled extension and empty-boundary transport are mathematically
coherent on source review.

The candidate was rejected on Q5. `IsTriadFunction.exists_isTriadFunction_isMorseOn_interior`
spans `Existence.lean:298–387`, **90 declaration lines** (102 including its documentation). The
shared-scope docstring preference is not a concrete unsplittability argument. The verdict requested
private documented helpers for the `(0,1)` value bound, critical-free/global-Morse assembly, and
possibly the support-controlled extension, leaving the final assembly at most 50 lines without
changing the public statement or construction.

Initial coordinator replay attempts missed newly landed upstream artifact dependencies caused by
using `-R` on the scratch root. These were harness errors, not candidate failures. Computing the
full TauCeti import closure and copying its pinned artifacts preceded the successful replay.
Coordinator evidence is under `.scratch/coordinator-review-smxy5iqd9-m2/`. B continues with one
repair run; A remains active. No full verifier or external CI is claimed.
