# MC §3.2.4 preflight — weak equivalences and pasting for squares

- **Target.** Prove all three statements: (1) a square with two parallel weak equivalences is
  homotopy cocartesian; (2) in a homotopy-cocartesian square, if a map out of the initial corner
  is a weak equivalence then the parallel map into the terminal corner is a weak equivalence;
  (3) the pasting law: of two squares sharing an edge, if the square containing the initial corner
  of the composite rectangle is homotopy cocartesian, the other is homotopy cocartesian exactly
  when the composite rectangle is. (Cisinski, Prop. 2.3.26 for the first assertion.)
- **Orientation.** Do not leave “parallel” or “a map out of the initial corner” ambiguous. Prove
  both edge orientations, or a precise general statement from which both immediately follow, with
  actual transpose consumers. Do not substitute only a convenient special case.
- **Pasting.** Use an explicit rectangle/composite-square construction with the correct shared
  edge, initial and terminal corners, and both directions of the stated equivalence. Do not replace
  it by the §3.2.5 gluing lemma, §3.2.7 dual assertions, or an informal diagram claim.
- **Dependencies.** Use accepted §1.1.4 two-out-of-three, §3.1.2 invariance, and integrated §3.2.3
  cofibrant-pushout/localized-isomorphism characterization and transpose. Preserve integrated
  §3.2.2's actual homotopy-colimit definition where needed.
- **Direction A.** `verify-cocartesian-pasting`, branch `pr/cocartesian-pasting`: direct
  localized-isomorphism/cofibrant-pushout and two-out-of-three argument for all statements.
- **Direction B.** `verify-cocartesian-pasting-alt`, branch `al/cocartesian-pasting`: independent
  homotopy-colimit/cocone-composition and rectangle universal-property route, with the same full
  parallel-edge and pasting scope.
- **Consumers.** Ordinary-import identity/parallel-weak-equivalence examples in both orientations,
  cancellation consumers, explicit rectangle round trips and both pasting directions, with
  non-vacuity or precise deferral. No definition-only consumer.
- **Base.** `8e6de039b3d6ba6485210b161084918cc1946971`, including integrated MC §3.2.3. Pins:
  Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual long_lines.py; exact-base scoped lint; native LocalAxioms; ordinary-import public
  signatures/principal axioms; focused isModule; conservative declaration spans at most 50 and new
  files below 1250 lines. No full verifier, push, PR, issue or comment.
- **Successor.** Recompute every dependent waiting label, then take the next ready target in the
  recorded order (currently MC §3.2.5). Keep reminder and backup bundle fresh for 08:00 UTC.
