# MC §3.2.4 Direction A — coordinator acceptance

Accepted `68cf8e4f24df6c39f64b0c188893c6be406e0007` on exact base
`8e6de039b3d6ba6485210b161084918cc1946971`, with two new files hashed `d92bf85b…` and
`93d46bb4…`. Both parallel-edge homotopy-cocartesian statements and both cancellations are proved.
The explicit six-object `HorizontalRectangle` has left/right/composite squares and the full
right-iff-composite law with both directions. The proof uses ordinary pushout pasting, a
pasted-colimit isomorphism and two-out-of-three, not the later gluing or dual results. Identity
consumers cover both edge orientations, both cancellations, rectangle round trip/shared edge and
both pasting directions.

Independent replay passed exact hashes/scope, actual long lines, the **4,536-job --wfail** build,
both source replays, **22** allowed ordinary-import axiom reports, native LocalAxioms (**118
declarations/zero violations**), focused module-system checking, exact-base lint (**117
declarations/13 linters/no findings**), and conservative spans at most **39/19**. MISTAKES.md
entry 289 records the short coordinator launch, not a proof failure. No full verifier or external
CI is claimed. A is selected for integration; B remains active.
