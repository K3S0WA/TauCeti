# AL §3.1.2 Direction A — coordinator acceptance

Accepted `c524217198b9f0e3047fccb872582d1d01efaa37` on
`pr/iso-inserter-accessible`, based on `f60b3cef9889131e0b3317734347d3aeb5f7e9ca`.
The exact source hashes are:

- `Iso/Basic.lean`: `745d9003414a8fcef47605a364fd7cfbc651bedef381331d41d0e5672e31f738`;
- `Iso/AccessibleLimits.lean`: `f3e223a69142002acfea9aedb4af1e3b087a625f235c5ce0464a6379b0aa7d91`;
- ordinary-import consumer: `9e37ef6ae3bfc78a9b059dda756cb8c4c1515cdccae9a9c485b32532618fdb88`.

`IsoInserter P Q` is exactly the category of pairs `(h, P h ≅ Q h)` with compatible morphisms.
The public API includes constructor/fields, morphism extensionality, forward/inverse compatibility,
projection, the structure natural isomorphism, `mkIso`, a fully faithful forgetful functor to the
ordinary inserter, and identity/discrete non-vacuity objects. The diagonal inverse-pair inserter
and `Bool` joint equifier impose precisely the two inverse equations. The explicit equivalence to
the canonical iso-inserter has definitional projection compatibilities; no independent-source
categorical pullback is substituted.

Accessibility and exact underlying-object presentability follow from the accepted joint-equifier
and inserter theorems. The projection preserves filtered colimits, λ-chain colimits and
κ-presentable objects. The ordinary-import consumer checks every conclusion, the equivalence and
both projection equalities, and proves a concrete `PUnit` object `ℵ₁`-presentable plus both
inverse equations.

Independent coordinator replay passed actual `long_lines.py`, the **2,850-job --wfail** build,
all three exact-source warning-fatal replays, **8** principal signature/axiom reports (only
`propext`, `Classical.choice`, `Quot.sound`), native LocalAxioms (**180 declarations/zero
violations**), the focused two-module `isModule` audit, exact-base scoped lint (**180
declarations/13 environment linters/no findings**), and declaration spans at most **18/27/11**.
The exact two-file TauCeti-only diff is clean.

This is local acceptance, not full verification or external CI. A is selected for integration;
Direction B remains active and will be reviewed independently.
