# ModelCategories §3.1.3 preflight — derived-colimit characterization

Canonical `ModelCategoryTheory/ModelCategories/README.md:299–305` requires the full equivalence:

- `C` has colimits of shape `J`;
- `colim ⋙ L` has a left derived functor `Lcolim` with
  `α : L_J ⋙ Lcolim ⟶ colim ⋙ L` for levelwise weak equivalences;
- `Lcolim` is left adjoint to the localized constant functor `Ho(const)`, with its unit compatible
  with the ordinary `colimConstAdj` unit and `α`, as in Mathlib `Adjunction.derived`;
- a cocone `c` exhibits a homotopy colimit exactly when `α_F` followed by the image of
  `colim.desc c` is an isomorphism `Lcolim.obj F ⟶ L.obj c.pt`.

Dependencies are accepted local §3.1.1 and Mathlib `IsLeftDerivedFunctor`/`Adjunction.derived`.
The canonical excerpt is `canonical-excerpt.md`.

Relevant existing APIs:

- `HomotopyColimits.lean`: `IsHomotopyColimitCocone`, `homotopyConst`, `homotopyConstFac`,
  `homotopyColimitMap`, `desc` and localization-independence;
- `HomotopyColimitInvarianceConsumer.lean`: comparison and point-extension consumers;
- Mathlib `Limits.HasLimits.colimConstAdj` for the ordinary colimit-constant adjunction;
- Mathlib `CategoryTheory.Functor.Derived.Adjunction` for derived unit/counit compatibility;
- local `DerivedAdjunction.lean` for the model-category special case, not to be confused with the
  generic derived-colimit premise in this target.

A statement merely transporting an isomorphism between localized points is not enough: the proof
must use the actual derived-adjunction Hom equivalence and the stated unit compatibility to show
the isomorphism criterion is equivalent to the universal Hom bijection.

## Ownership and base

Current upstream `acc4df3b14` has no `HomotopyColimits.lean` or this characterization. Live
`Lcolim` open-PR search returned zero with complete results. The nine broad derived-colimit hits
are unrelated quasicategory/abelian/scheme/generalized-cohomology work. Roadmap issue #7256 is our
own claim and #8241 is explicitly disjoint ReedyCategories work. Raw summary:
`api/live-search.json`.

Base for both worktrees: `9cc09120631fca1823b2744d0dd5daeb1b6d854c`, containing newest upstream
main and accepted local §3.1.1/§3.1.2. Lean 4.38.0-rc2; Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

- Direction A: `../verify-homotopy-derived-colimit`, branch `pr/homotopy-derived-colimit`.
  Prove the equivalence directly through the derived-adjunction Hom equivalence and the stated
  unit compatibility, then identify `IsHomotopyColimitCocone` with invertibility of the induced
  derived-colimit comparison.
- Direction B: `../verify-homotopy-derived-colimit-alt`, branch
  `al/homotopy-derived-colimit`. Use an independent universal-property/mates or Yoneda argument,
  canonicalizing the localization if useful, rather than duplicating A's direct Hom-equivalence
  assembly.

Both must prove the full iff and include a concrete consumer with an actual derived-colimit pair,
its adjunction and the unit compatibility; an isomorphism between localized points alone is not a
valid consumer. Run named builds, warning-fatal replays, actual `long_lines.py`, exact-base scoped
lint, native LocalAxioms, principal axiom reports and a Q5 declaration-span audit (maximum 50).
Commit only TauCeti changes. No full verifier, push, PR, issue or comment is authorized. Disk after
allocation is 64 GiB free; the 15/10 GiB small-build start/floor rules apply. Zero accepted
solutions at launch.
