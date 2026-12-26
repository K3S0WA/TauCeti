# MC §5.1.1 — right-induced half accepted

Exact accepted head: `c21ae7f15f234c33e4b31b05e41e31c5b0a590ab` on `pr/induced-model`, one
commit over `8bcfd8b4abc7759771bcd9f50daf7fa8d48f996a`.

`HomotopicalAlgebra.exists_rightInduced_iff` gives the exact right-lifted acyclicity criterion and
all five class equalities. The necessity direction uses the actual trivial-cofibration equality;
sufficiency uses inverse-image two-out-of-three and the factorization/lifting retract argument,
then `ModelCategory.mk'`. No local-presentability or accessibility premise or conclusion is added.

Coordinator checks on the exact clean head: both source files match the commit and pass
warning-fatal replay; seven principal axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`; native LocalAxioms passes 19 declarations with zero violations. The member's named
build passes 2,750 jobs and exact-base scoped lint passes 19 declarations/13 linters/no findings.
The full verifier and downstream suite were not run. The left-induced half remains active in the
swarm; no final combined §5.1.1 integration or publication is claimed here.
