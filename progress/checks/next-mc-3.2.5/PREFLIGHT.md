# MC §3.2.5 preflight — gluing lemma for cofibrant spans

- **Target.** Prove the gluing lemma for cofibrant spans: a map of spans of cofibrant objects whose
  two legs on each span are all cofibrations and whose three components are weak equivalences
  induces a weak equivalence of pushouts. The form in which only the legs toward one side are
  cofibrations is the later §3.3.5 and is not this target. (Cisinski, Cor. 2.3.17.)
- **Statement.** Use actual span diagrams and the induced pushout/colimit morphism. Preserve every
  object-cofibrancy, both-leg cofibration and all-three-component weak-equivalence hypothesis. Do
  not replace them by projective cofibrancy of a single square or by the §3.2.4 pasting law.
- **Dependencies.** Use accepted MC §1.1.1 left-Quillen/Brown preservation, §2.1.1 as applicable,
  and the projective span structure of §3.2.1. Projective cofibrancy of a span is exactly that its
  three objects are cofibrant and both legs are cofibrations.
- **Direction A.** `verify-cofibrant-span-gluing`, branch `pr/cofibrant-span-gluing`: direct
  left-Quillen-colimit/Brown-preservation proof.
- **Direction B.** `verify-cofibrant-span-gluing-alt`, branch `al/cofibrant-span-gluing`:
  independent projective-resolution/arrow-level proof of the same full statement.
- **Consumers.** Ordinary-import identity-span and nontrivial pushout-map consumers with explicit
  objects/cofibrations or a precise non-vacuity argument. Do not use a definition-only consumer or
  the later one-sided gluing theorem.
- **Base.** `c445fbb8cd809698f6d9f094f149227349b031c0`, including integrated MC §3.2.4. Pins:
  Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual long_lines.py; exact-base scoped lint; native LocalAxioms; ordinary-import public
  signatures/principal axioms; focused isModule; conservative spans at most 50 and new files below
  1250 lines. No full verifier, push, PR, issue or comment.
- **Successor.** Recompute all dependent waiting labels, then take MC §3.2.6 followed by the newly
  ready §3.3.2 and §3.3.3. Keep reminder and backup bundle fresh for 08:00 UTC collection.
