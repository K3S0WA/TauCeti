# MC §1.2.1 Direction B — documentation rejection and budget exhaustion

Reviewed validation-track commit `e5c78f6ffe7ca5c4d17b3bffde5dd2590a1ce33e`. It copies Direction
A's core byte-identically (SHA-256 `e19aa847…d3`) and adds an independent 192-line trivial-Type
consumer (SHA-256 `9a569502f4fcd5f83b93e043213f7654064f3ea60e3bf3077a2c0ca09b241ef1`). The
consumer constructs a named trivial model structure, all five class-identification lemmas, Brown's
premise and actual canonical derived pairs, then exercises transport, comparison/fac, uniqueness
against `Iso.refl`, `∃!` and both counit isos at `PUnit`. Its report also supplies ordinary-math Q3
counterexamples and records the redundant retained identity premise honestly. Member checks report
42 scoped-lint declarations, 43 native declarations/zero violations and 16 allowlisted principal
axiom reports.

The branch was rejected because the copied core still contains the forbidden `TauCetiRoadmap`
reference at lines 21–24, the same documentation defect rejected in Direction A. The requested
repair was the equivalent of A's four-line documentation-only commit `e0b94bd113`. Ultramath then
reported that m2's model budget was spent and it cannot continue. This validation branch is not an
accepted second solution; its consumer and report remain local supporting evidence only. Direction
A remains active with its repaired core. No full verifier or external CI is claimed.
