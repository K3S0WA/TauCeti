# AL §3.1.2 Direction B — coordinator acceptance

Accepted `72e6e6b3238eabe38775237914e2c76c5df9d0c8` on
`al/iso-inserter-accessible`, based on `f60b3cef9889131e0b3317734347d3aeb5f7e9ca`.
The exact source hashes are:

- `IsoInserter/Basic.lean`: `fca30824c74df5d2aed3bc1ee6dc16622f5c39c5df0c85b202d569c25907ca1b`;
- `IsoInserter/AccessibleLimits.lean`: `1f2ec27900247ed9beaaa749e0a577c5c98c3352c6a080d6d0c742ed526af61f`;
- `Presentable/Pi.lean`: `2e28babf7e34d19d17224233d75d8e1ee5bf3967d6775440ead1ef63ec7e7f33`;
- ordinary-import consumer: `4529bf73a40d037a5787a0715b0695f9bb265083420c17b8995aa1f8b6015c7a`.

The independent diagonal reduction is
`CategoricalPullback (P.prod' Q) (Functor.diag G)`. Its objects are
`(h,g,(P h,Q h) ≅ (g,g))`. The canonical embedding sends `(h,e)` to
`(h,Q h,(e,Iso.refl _))`; the reverse comparison composes the first structural isomorphism with
the inverse of the second. Named unit/counit isomorphisms prove the actual equivalence, with
strict first-projection compatibilities. The canonical `self` section is provided without the
false general assertion `IsoInserter P P ≌ H`.

Accepted AL §3.1.1 then proves accessibility. Presentability reduces to the first pullback
component and preservation by `Q`, giving exactly the underlying-object iff. Filtered/chain
colimit preservation follows from the first projection; the class-level preservation and
reflection results expose both directions. The added product/diagonal helpers in `Pi.lean` have
minimal hypotheses. `TypeWitness.typePUnit` supplies explicit `ℵ₁` non-vacuity.

Independent coordinator replay passed actual `long_lines.py`, the **2,860-job --wfail** build,
all four exact-source warning-fatal replays, **12** principal/helper signature/axiom reports
(only `propext`, `Classical.choice`, `Quot.sound`), native LocalAxioms (**192 declarations/zero
violations**), the focused three-module `isModule` audit, exact-base scoped lint (**189
declarations/13 environment linters/no findings**), and declaration spans at most **13/30/45**.
The exact three-file TauCeti-only diff is clean.

The coordinator initially included a declarations-free `#check`/`#print axioms` consumer in the
span audit. Removing that empty audit scope fixed the harness; no candidate source changed.
This is a complete local alternative, not full verification or external CI. A remains selected
and integrated; B is preserved at its exact accepted head and is not stacked. The run ended
solved with both accepted.
