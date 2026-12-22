# Corrected GT1.5.01 Direction A — conditional helper and interface limitation

Head `aa202082906e88b81b0c1e16dda2074edbad2874` on `pr/tubular-uniqueness-linear`, base
`4439b07132087ce79efeeea6c9398909eb6a6baf`, contains the earlier framed Alexander construction
plus `UniquenessObstruction.lean`. It is accepted only as a conditional helper and a precise
interface limitation, not as unrestricted GT1.5.01.

The initial wrapper was rejected for adding compactness, whole trivial-bundle domains and a
supplied `HasTransitionFDeriv`. The response now documents those assumptions rather than hiding
them. The new kink homeomorphism `v ↦ min v (2v)` is a genuine topological homeomorphism and
framed tube on the whole trivial real line. The packaged theorem proves its tubular structure and
that no linear family `A` satisfies `HasTransitionFDeriv` for the identity/kink transition:
opposite-side first-order bounds at `ε = 1/4` contradict one another, even without continuity of
`A`. This explains why the topological interface does not supply the analytic premise. It is not
claimed as a counterexample to the corrected endpoint law itself.

The conditional framed construction and reflection consumer preserve `Φ H_1 = g`. Independent
replay of all four changed modules against the 50-module/300-part closure passed warning-fatal;
the named build passed **6,288 jobs**, all conditional/reflection/kink axiom reports contain only
propext/Classical.choice/Quot.sound, and native LocalAxioms passed **108 declarations, zero
violations**. All 37 added declarations have maximum span 34 and maximum proof measure 28, with
nothing over 50. Source hashes and clean worktree match. Direction B remains active; no positive
delivery or full verifier is claimed.
