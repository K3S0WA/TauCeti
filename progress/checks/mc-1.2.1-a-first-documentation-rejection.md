# MC §1.2.1 Direction A — first submission documentation rejection

Reviewed submitted commit `44d104e4fbcd6bbbfe48c553f26fe59361f9e4f8`, with core SHA-256
`e19aa8475206d0d2712107a24966192eb91a0ecbc3bd5356b6ff186772d848d3` and consumer SHA-256
`9f01929c75dde5933aed114ae5962c1055bebff4932fd80be05fa218ce0988d8`.

The source and report contain the requested weak-equivalence transport, named
`Functor.leftDerivedUnique` comparison, exact counit compatibility, standalone uniqueness and `∃!`,
and the full theorem giving both counit isomorphisms on the disjunction of the two differently
instantiated cofibrant predicates. The Brown hypotheses retain arbitrary `F`; no Quillen premise or
cofibration/fibration equality is added. The member's native LocalAxioms log reports 41 declarations
and zero violations, and all 13 principal reports contain only the allowed three axioms. The
ordinary consumer uses an actual canonical `totalLeftDerived` pair on
`CochainComplex.Plus (ModuleCat.{0} ℤ)`.

The submission was nevertheless rejected: `ModelStructureIndependence.lean:21–24` has a
`## References` entry citing `TauCetiRoadmap` and §1.2.1. Roadmap/process attribution is forbidden
in canonical library docstrings by recurring rule 8 and MISTAKES.md entries 8 and 43. Scoped lint
does not enforce this textual rule. The requested repair is documentation-only: remove that
citation, preserve the mathematical module description and declarations, commit and replay the
affected checks and hashes. No acceptance, full verifier or external CI is claimed from the first
submission.
