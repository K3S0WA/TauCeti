# MC §3.2.6 preflight — projective transfinite diagrams

- **Target.** For a model category `C` with small colimits and a small nonempty well-ordered set
  `T`, prove that `T ⥤ C` has the projective model structure with levelwise weak equivalences and
  fibrations. Characterize its cofibrant diagrams `X` by the condition that, for every `t`, the
  canonical map from the colimit of `X` restricted to `s < t` into `X t` is a cofibration. Prove
  that a levelwise weak equivalence between such cofibrant diagrams induces a weak equivalence of
  their colimits. (Cisinski, Prop. 2.3.13, Cors 2.3.18–2.3.19; Hovey, Thm 5.1.3 for direct
  categories.)
- **Full scope.** Keep `C` cocomplete and `T` arbitrary small, nonempty and well-ordered; do not
  prove only finite chains, a successor-only model structure, or a gluing lemma without the model
  structure and latching characterization. The final theorem must concern the actual induced map
  between the two chosen colimits of the diagrams.
- **Dependencies.** Use accepted MC §1.1.1 Brown preservation, §3.1.4 homotopy-colimit/resolution
  calculus, and Mathlib `ModelCategory.mk'` and transfinite-composition APIs as appropriate. Do
  not substitute §3.2.7 dual assertions or an unproved appeal to a different projective structure.
- **Direction A.** `verify-transfinite-projective`, branch `pr/transfinite-projective`: direct
  projective/Reedy induction and transfinite-composition proof.
- **Direction B.** `verify-transfinite-projective-alt`, branch `al/transfinite-projective`:
  independent latching-map/gluing induction proof with the same full model-structure and final
  colimit conclusions.
- **Consumers.** Ordinary-import finite nonempty well-order instances with explicit latching data,
  an actual levelwise weak-equivalence comparison, and non-vacuity or precise deferral. Include
  identity/initial diagrams where useful, but do not make the main result finite-only.
- **Base.** `5e244262d4b844e9bae2b2cd71868cb7226209eb`, including integrated MC §3.2.5. Pins:
  Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual long_lines.py; exact-base scoped lint; native LocalAxioms; ordinary-import public
  signatures/principal axioms; focused isModule; conservative spans at most 50 and new files below
  1250 lines. No full verifier, push, PR, issue or comment.
- **Successor.** Recompute all dependent waiting labels, then take MC §3.2.7 followed by §3.3.2
  and §3.3.3. Keep reminder and backup bundle fresh for 08:00 UTC collection.
