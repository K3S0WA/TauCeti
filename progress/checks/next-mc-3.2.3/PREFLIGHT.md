# MC §3.2.3 preflight — homotopy-cocartesian pushout squares

- **Target.** Prove all three statements: (1) a pushout square whose four maps are cofibrations
  between cofibrant objects is homotopy cocartesian; (2) a square is homotopy cocartesian exactly
  when it is isomorphic **in the homotopy category of commutative squares** to such a pushout
  square; and (3) it is homotopy cocartesian exactly when its transpose is. (Cisinski, Ex. 2.3.23,
  Rem. 2.3.24, Prop. 2.3.25.)
- **Scope.** Use integrated MC §3.2.2 `CommutativeSquare.IsHomotopyCocartesian` with the actual
  span/cocone, accepted §3.1.2 invariance and §3.1.4 resolution criteria, and the projective
  square/span structures of §3.2.1. Do not substitute MC §3.2.4 pasting/weak-equivalence statements
  or the §3.2.5 gluing lemma.
- **Isomorphism.** The characterization requires a genuine `Iso` in the localized category of
  squares, with projective levelwise weak equivalences, not merely an ordinary isomorphism of
  objects in `C`, a componentwise comparison, or a weaker existence claim.
- **Transpose.** Transpose swaps the two middle corners of a square while preserving its initial
  and terminal corners. It is not the opposite-category operation used for homotopy-cartesian
  duality. Provide the actual transpose construction, round trips, and both directions of the
  homotopy-cocartesian equivalence.
- **Direction A.** `verify-cocartesian-pushout`, branch `pr/cocartesian-pushout`: direct
  cofibrant-resolution/pushout argument and the localized-square characterization.
- **Direction B.** `verify-cocartesian-pushout-alt`, branch `al/cocartesian-pushout`: independent
  universal-property/localization and transpose formulation leading to the same full result.
- **Consumers.** Ordinary-import cofibrant identity/pushout consumers, a meaningful localized-Iso
  consumer, and transpose round-trip/equivalence witnesses with explicit non-vacuity or precise
  deferral. No trivial restatement of the definitions as a consumer.
- **Base.** `8114f0a3cf3983666de442553cbc6ec9f0419495`, including integrated AL §6.1.1 and MC
  §3.2.2. Pins: Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Checks.** Exact committed hashes and clean TauCeti-only diff; named builds; warning-fatal
  replay of every changed source; actual long_lines.py; exact-base scoped lint; native LocalAxioms;
  ordinary-import public signatures/principal axioms; focused changed-module isModule; declaration
  spans at most 50 and new files below 1250 lines. No full verifier, push, PR, issue or comment.
- **Successor.** Recompute every dependent waiting label, then take MC §3.2.4. Keep the reminder
  and backup bundle fresh for 08:00 UTC collection.
