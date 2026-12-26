# MC §6.1.3 launch specification

Base `fcb8232c8d923e2edb951ad870351b7719dfa507` includes the accepted strictMap MC §5.1.3.
Use two Kimi members, 400 steps each, 720 minutes, maximum reasoning.

For small D and combinatorial M with I,J, prove projective D ⥤ M is combinatorial with the
explicit ofHoms family D(d,−)·i (and J). Also prove the cofibrantly generated form with small
limits/colimits and both HasSmallObjectArgument.{w} premises. Give exact levelwise weak
equivalences/fibrations and cofibration/trivial-cofibration/trivial-fibration computations,
with a named/scoped structure as appropriate. Use ofHoms, strictMap_ofHoms and
isSmall_strictMap in universe w; no map-based generators, max-universe LP or artificial
Arrow-smallness. Identify strict images under the left adjoint with the explicit representable
family.

- m1: `verify-cat-presentability`, NEW `pr/projective-diagram-model`: accepted strictMap right
  induction on colimit-constant adjunction.
- m2: `verify-accessibility-completeness-r3`, NEW `al/projective-diagram-model`: independent
  direct recognition/lifting route.

Do not start MC §6.1.1/6.1.2 or modify MC §4.2.3. No push/PR/issue/comment/other refs, sorry,
new axioms, native_decide, set_option or system Lean. Use the pinned wrapper with absolute
worktree and consumer paths. Disk: 15 GiB before builds, 10 GiB minimum. Lines <=100, files
<1250, spans <=50, consumers outside the library. Require exact committed statements, math
explanation, changed-module --wfail build, all source replays, ordinary consumer, standard-only
principal axioms, exact-base lint and native LocalAxioms. Report exact head/base/files/checks
and every gap. No verifier/CI/publication/stacked PR.

Eight accidental default-size launches were stopped before work: `smy4ix9bi`, `smy4iy0bf`,
`smy4iypuw`, `smy4izaz7`, `smy4izwrp`, `smy4j0lr6`, and `smy4j223s`. No accepted work exists
on those runs. This file is the authoritative short launch task for the corrected call.
