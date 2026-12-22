# GT1.5.01 Direction B — counterexample acceptance

Candidate `5adaf92572f975c24a1ed76f71665ad7d429fdfd` on `al/tubular-uniqueness`, base
`4439b07132087ce79efeeea6c9398909eb6a6baf`, adds the 211-line module
`TauCeti/Geometry/Manifold/TubularNeighborhood/UniquenessCounterexample.lean`, SHA-256
`de3a359dece6a810d64885af1d5a58cda624b3acef77cd3b6be0e1ab0c52feff`.

`TubularNeighborhoodIsotopy` faithfully requires an open total time–space domain, jointly
continuous identification, tubular data on every time slice, and literal prescribed maps on a
common endpoint domain. Identity and reflection on the trivial real line both satisfy every
tubular field. The main theorem rules out an isotopy between them: compactness supplies a common
nonzero vertical path, whose identification changes sign and must vanish by the intermediate value
theorem, contradicting slice injectivity and zero-section preservation. The report correctly
limits the claim to the standard open-total-domain interface. This is a counterexample, not a
positive uniqueness theorem.

Independent replay passed warning-fatal, the named build passed **4,060 jobs**, the ordinary
consumer and all direct axiom reports contain only propext/Classical.choice/Quot.sound, and native
LocalAxioms passed **33 declarations, zero violations**. Independent Q5 maximum declaration span
is 36 and maximum proof measure 32; maximum source width is 98 columns. Source hash, diff-check
and clean worktree pass.

The same primary source, Reinhard Schultz pp. 5–6, confirms the necessary vector-bundle comparison
at the endpoint. Both directions are accepted only as counterexamples to the literal formulation;
the corrected run retains `Φ H_1 = g`. No positive delivery or full verifier is claimed.
