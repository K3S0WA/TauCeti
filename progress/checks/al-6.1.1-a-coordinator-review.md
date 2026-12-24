# AL §6.1.1 Direction A — coordinator acceptance

Accepted corrected head `6aebb05153bda318e837d9a58312434080420ee2`, two linear commits above
`c444a7adfe2e54e33b086c00d3ec8a8e5a851e48`. The clean six-file TauCeti-only diff has hashes
`3a314b1be620af5e2047004a9245aa3217ec091031b563f7566be9993f2c12fa` for the inserter module,
`6577b3aef68b58d591c33f294f430b8cd25e7b214aaacb3d0dbdea8fa5bc854d` for the equifier,
`22a70b340abf5ff450d1cf44783bf9f7650e018445968a857dc95dfc3689db22` for the categorical pullback,
`ecccb8cd24388709e9bf70a7b8745642682f6622acd3c1a8ae6b8e0b972e4b5a` for algebras,
`c8d0b2a4dca31450b9ce1ecbe4f6777ec931d9926cd3711de0486aefc13df9b1` for coalgebras, and
`8f3e45b292b7a2d361e776072694c17220d059994d893b003cbe6c5ac115227c` for consumers.

All 19 required cardinal-free conclusions are present: inserter/projection, equifier/inclusion,
the actual `CategoricalPullback` and both projections, and all six Layer-5 algebra/coalgebra
families with all six forgetful functors. The direct proof uses Mathlib uniformization, accepted
ordinal chains, `Cardinal.SharplyLT`, and the accepted parametrized theorems. The cospan sources
are uniformized separately before common sharp cardinals are chosen. No held AL §3.2.1/§3.2.2
dependency or residual cardinal/presentability premise occurs. All nine consumers use identity
data on `Type` and provide explicit objects.

The first head was rejected only because two conservative declaration spans were 51. The
correction removes six lines in the pseudopullback module alone; the other five files and all
public results are unchanged. Coordinator span maxima are now **43/43/49/43/38/13**, with the
three pseudopullback declarations at **48/49/48**. The 50-line gate was not weakened.

Independent corrected-head replay passed exact history/hash/scope and forbidden-construct checks,
actual `long_lines.py`, the **2,896-job --wfail** build, all six exact-source warning-fatal
replays, **28** ordinary-import signature/principal axiom reports and all consumers (only
`propext`, `Classical.choice`, `Quot.sound`), native LocalAxioms (**216 declarations/zero
violations**), focused six-module `isModule`, exact-base scoped lint (**214 declarations/13
environment linters/no findings**), and final hash/diff checks. MISTAKES.md entries 283–284 record
coordinator launch issues, not proof failures. No full verifier or external CI is claimed. A is
selected for integration; B remains an accepted alternative.
