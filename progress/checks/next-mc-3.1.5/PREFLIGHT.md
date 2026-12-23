# MC §3.1.5 preflight — left Quillen functors preserve homotopy colimits

- **Target.** A left Quillen `Φ : C ⥤ C'` preserving the initial object and colimits of shape `J`,
  with model structures as in §3.1.4 on `J ⥤ C` and `J ⥤ C'` for which postcomposition with `Φ` is
  left Quillen and whose cofibrant diagrams are levelwise cofibrant, sends a cocone with cofibrant
  point `X` on levelwise cofibrant `F` exhibiting a homotopy colimit to one exhibiting a homotopy
  colimit.
- **Canonical route.** Postcomposition preserves cofibrant objects because `Φ` preserves the initial
  object; `colim` is left Quillen. For a cofibrant resolution `F' ⟶ F`, postcomposition gives a
  cofibrant diagram and a levelwise weak equivalence by §1.1.1. The induced map is, up to the
  colimit-preservation isomorphism `colim (F' ⋙ Φ) ≅ Φ (colim F')`, the image of `colim F' ⟶ X`.
  That map is a weak equivalence between cofibrant objects by §3.1.4, so its image is one by §1.1.1.
  Conclude by §3.1.4.
- **Base.** `c4d4a5bba25aa047e56d6c2f90dc3b57a8abc3a8`, including accepted MC §1.1.1 and the newly
  integrated §3.1.4 in `DerivedColimits.lean`. Pins: Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Claim.** Live TauCetiRoadmap#7256 explicitly lists MC §3.1.5. No unrelated work or geometric
  topology.
- **Direction A.** `verify-homotopy-colimit-quillen`, branch `pr/homotopy-colimit-quillen`: direct
  cofibrant-resolution proof using postcomposition, Brown's restricted preservation and the colimit
  comparison isomorphism.
- **Direction B.** `verify-homotopy-colimit-quillen-alt`, branch `al/homotopy-colimit-quillen`:
  independent derived-functor/localization or universal-property argument, not a duplicate of A's
  resolution-square assembly, while delivering the same point/diagram cofibrancy conclusions.
- **Consumers.** Meaningful identity-functor consumer and explicit non-vacuity or a precise deferral.
- **Checks.** Named builds, warning-fatal replays, actual long_lines.py, exact-base scoped lint,
  native LocalAxioms, ordinary-import signatures/principal axioms, focused module-system audit,
  declaration spans at most 50 and clean TauCeti-only diff. No full verifier, push, PR, issue or
  comment. Small builds require 15 GiB free and a 10 GiB floor; current free space is 48 GiB.
