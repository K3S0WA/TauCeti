# MC §2.3.2 — coordinator API watchpoints

This is review support only, not a candidate proof or a new direction.

- `Mathlib.AlgebraicTopology.ModelCategory.Basic` defines `ModelCategory C` with three data-class
  fields (`categoryWithFibrations`, `categoryWithCofibrations`,
  `categoryWithWeakEquivalences`), followed by finite-limit/colimit and axiom fields which are
  propositions. A final `M₁ = M₂` proof must handle all three data fields; generic proof
  irrelevance alone is not a complete argument.
- `trivialCofibrations_rlp` in `Instances.lean` states
  `(trivialCofibrations C).rlp = fibrations C`. Thus after cofibrations and weak equivalences are
  identified, the fibration property is determined by the first weak factorization system.
- `trivialFibrations_llp` and `cofibrations_rlp` identify the other factorization pair. These are
  relevant to showing that good cylinders agree once cofibrations agree.
- Accepted local `Localization.lean` proves arbitrary-map `weakEquivalence_iff_isIso_map` by
  cofibrant then fibrant resolution and a private bifibrant inversion lemma. Any alternative
  direction must not silently reuse only the bifibrant special case for arbitrary morphisms.
- `FundamentalLemma.lean` provides `bijective_leftHomotopyClassToHom` and
  `LeftHomotopyRel.iff_map_eq`; `Cylinder.exists_very_good` supplies a good cylinder with a
  cofibrant inclusion and trivial-fibrant projection. Review should check that changing model
  structures really transports those good-cylinder hypotheses, not merely the underlying
  precylinder.
- `HomotopyExtension.lean` is MC §2.3.1, not the uniqueness theorem; it may supply exact-lift
  helpers but is not itself a duplicate of §2.3.2.

No declaration named `ModelCategory.ext` was found in the pinned source. A generated or local
extensionality proof must be inspected when submitted rather than assumed to exist.
