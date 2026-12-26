# MC §4.2.4 — left proper Smith form proved and integrated

Accepted source head: `561b9205f4535013141841c035f8f9a458ef0779` on `al/left-proper-smith`.
Integrated head: `777f2e3aef578462b7378a4f02398b714733a9ca` on `integrated/left-proper-smith`
and `programme`, over `d165b7bd15e760319e6b1c6a8780aebd3415a2f7`.

`HomotopicalAlgebra.exists_leftProperModelCategory_of_hasSmallFilteredGenerator` retains the exact
small filtered-colimit presentation, isomorphisms and two-out-of-three, filtered-colimit stability,
`I.rlp ≤ W`, and the vertical two-pushout premise. It produces the prescribed weak-equivalence,
cofibration and fibration classes, a small generating `J`, and `IsLeftProper C`.

Direction A proves accessibility from bounded filtered subpresentations and retract stability by a
split-epimorphism colimit. Direction B proves saturation of the strong cobase-change stabilizer,
Smith's two stability conditions, and left properness. The three main Direction A sources are
byte-identical between acceptance and integration.

The integrated exact head passes a 3,016-job `--wfail` build, all seven exact-source warning-fatal
replays, six standard-only principal axiom reports, native LocalAxioms 59 declarations/zero
violations, and exact-base scoped lint 58 declarations/13 environment linters/no findings. No full
verifier or external CI is claimed. No push, PR, issue or comment was made.
