# MC §4.1.2 preflight — accessible factors and replacements

- **Target.** For both functorial factorizations of an accessible model category, with accessible
  middle-object functors `Z : Arrow C ⥤ C`, prove that the first and second factor endofunctors on
  `Arrow C` are accessible, and that the induced cofibrant and fibrant replacement functors `C ⥤ C`
  are accessible. Keep the canonical `IsAccessibleModel` from §4.1.1; do not introduce a parallel
  accessibility class or hide the factorization data.
- **Pinned structure.** `FunctorialFactorizationData` has `Z : Arrow C ⥤ C`,
  `i : Arrow.leftFunc ⟶ Z`, and `p : Z ⟶ Arrow.rightFunc`. Existing `Arrow.leftFunc` and
  `Arrow.rightFunc` accessibility instances and the `fd.Z.IsAccessible` premise are available.
- **Factor-endofunctor route.** Define the first-factor endofunctor on `Arrow C` by
  `f ↦ Arrow.mk (fd.i.app f)`, with morphism map `fd.Z.map φ.right` and the square from
  `fd.i.naturality φ.right`. Define the second-factor endofunctor analogously using `fd.p`. A generic
  natural-transformation arrow-endofunctor construction may be used: for `α : F ⟶ G`, take object
  `α.app f` and map `G.map φ.right`. Prove its accessibility from accessibility of both `F` and `G`
  by comparing colimit diagrams componentwise. Specialize to `i` and `p`; do not assert that `Z`
  alone proves this without a colimit argument.
- **Replacement route.** The initial-map and terminal-map functors `C ⥤ Arrow C` preserve colimits
  by initial/terminal hom extensionality. Cofibrant replacement is the composite of the initial-map
  functor with `Z`; fibrant replacement is the composite of the terminal-map functor with `Z`.
  Prove accessibility by composition, exposing the actual middle object and the trivial
  fibration/trivial cofibration as appropriate. The identity-left example has `Z = Arrow.leftFunc`.
- **Directions.** A develops the generic natural-transformation/factor-endofunctor accessibility
  lemma, then obtains the factors and both replacements. B constructs the factor functors and
  replacements directly, with a separate initial/terminal-map accessibility proof and ordinary
  computation lemmas. Both must produce the full factor and replacement results, not only the
  middle-object accessibility already in §4.1.1.
- **Consumers.** Ordinary-import consumers must check both factor accessibility statements, both
  replacement accessibility statements, and a concrete identity-left factorization on `Type w`.
  Check actual signatures and only the three standard axioms. No anonymous examples.
- **Limits.** Files below 1,250 lines, declarations at most 50 conservative lines, total below
  3,000. Use named definitions for the factor and replacement functors with public computation APIs.
  No full verifier, push, PR, issue or comment. Reuse `verify-transfinite-projective` and `-alt`
  sequentially after confirming the accepted heads are in the verified bundle.
- **Ownership/readiness.** §4.1.1 is integrated at `b589c2a55af`; fresh exact open-PR searches for
  accessible factorization and accessible model category factorization returned zero with
  `incomplete_results=false` (raw files in `api/`). #7256 covers this target. ReedyCategories #8241
  and TauCetiRoadmap #285 remain excluded. Base: `b894e47ee6f534f6cf71402046f9de37c9bc6abf`.
  Lean 4.38.0-rc2, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, 16 GiB free.
- **Checks.** Exact commit/hashes, named builds, warning-fatal replays, actual `long_lines.py`,
  exact-base lint, native LocalAxioms, focused isModule, declaration spans and ordinary-import
  signature/axiom checks. Use `tauceti.py --repo ABSOLUTE_WORKTREE` and absolute consumer paths.
