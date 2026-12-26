# SUPERSEDED — statement-fidelity correction 2026-12-26

`claude-notes` `6abcd908ccb` (section E) shows that the `I.map F` formulation is nearly
empty: isomorphism closure makes the generators proper classes in ordinary large categories,
and the `max w uC` locally-presentable universe forces a preorder by Freyd's theorem. The two
small-object criteria have the same defect. The compilation evidence below is preserved, but
this is **not an accepted solution of MC §5.1.3**. Restatement with `I.strictMap F` and
`J.strictMap F` in universe `w` is required before use, and MC §6.1.3 is blocked meanwhile.

# MC §5.1.3 Direction B — coordinator acceptance

Accepted head: `b347659008f1ed84f381564ef605b4f9c30c48d7`, directly over
`f0dbe4f3a3f843443e4d100e3fcd16e09f8d05f4`, on `al/induced-generators`.
The two submitted files are byte-identical to the committed sources.

## Mathematical review

The adjunction identities identify `(I.map F).rlp` and `(J.map F).rlp` with the inverse
images of the trivial fibrations and fibrations. The existence criterion is reduced to
`exists_rightInduced_iff`, with all five output classes shown explicitly. The cofibrantly
generated form uses the actual mapped classes and discharges their smallness from the
small-object premises. The conditional combinatorial construction uses the same mapped
classes and the acyclicity hypothesis.

At generation universe `max w uC`, `C` is small and locally small, hence `Arrow C` is small.
Therefore every morphism property on `C` is small. This is a valid reason for smallness of
`I.map F` and `J.map F`; it does not infer isoClosure smallness from strict-image smallness.
No accessibility-only or five-class-free substitute was accepted.

## Independent checks

- Exact clean head, parent, two-file `+270` scope, hashes, forbidden constructs and line widths.
- Named two-module `--wfail` build: **2,772 jobs, pass**.
- Both warning-fatal source replays and the ordinary-import consumer: pass.
- Five principal `#print axioms` reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **8 declarations, zero violations**.
- Exact-base scoped lint: **8 declarations, 13 environment linters, no findings**.

The member's earlier scoped-lint attempt used the wrong toolchain and was not counted. The
coordinator reran the corrected pinned command after reclaiming disk space. No full verifier,
external CI, push, PR, issue or comment is claimed. The swarm was closed solved; the unneeded
alternative branch remains preserved without acceptance.
