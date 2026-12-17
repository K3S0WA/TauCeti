# AL-5.1.1: recovered implementation failures

This is a historical record, not an outstanding mathematical blocker. Two proof formulations failed
before the present formulation succeeded:

1. `NatIso.ofComponents` with default naturality automation, and then `cat_disch`, did not apply
   extensionality to the new structure morphisms. Exact output is retained in
   `../logs/compile-draft-2.log` and `../logs/compile-draft-3.log`.
2. Components built with `Endofunctor.Algebra.isoMk`, `Endofunctor.Coalgebra.isoMk`, and
   `Inserter.mkIso` left projection and dependent-transparency goals under simplification and
   rewriting. Exact output and the signature probe are retained in
   `../logs/compile-draft-4.log` through `../logs/compile-draft-8.log` and
   `../logs/probe.log`.

The successful formulation uses the definitional round trips and `Iso.refl` components. It pushes
composition projections with `comp_f` or `Inserter.comp_hom` before simplification. The only two
`change` steps are individually documented in the triangle proofs; no transport, `erw`, or
heterogeneous equality is used.

Coordinator note for programme rule 18: these were two failed formulations followed by recovery.
Please add any required root-level blocked/recovered entry to `progress/HELP.md`. I did not edit
that root file, and the target is not blocked now. The final source and successful verifier are in
the parent member directory.
