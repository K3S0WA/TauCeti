# MC §5.1.1 — left-induced half accepted

Exact accepted head: `3e2ae66a1fc8cb4c254f337795ed9c6ce5366d4c` on `al/induced-model`, one
commit over `8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a`.

`HomotopicalAlgebra.exists_leftInduced_iff` gives the exact left-lifted acyclicity criterion and all
five class equalities. Both intersection arguments are present: trivial cofibrations via the left
lifting retract and trivial fibrations via the right lifting retract. Necessity uses the actual
induced trivial-fibration equality.

Coordinator warning-fatal replays of the core, consumer and PublicAudit pass. Fourteen PublicAudit
principal reports contain only the three standard axioms. Native LocalAxioms passes 51 declarations
with zero violations. The member's named build passes 1,850 jobs and exact-base scoped lint passes
51 declarations/13 linters/no findings. The full verifier and downstream suite were not run.
