# ModelCategories §2.2.1 preflight — Quillen equivalences

Canonical `ModelCategoryTheory/ModelCategories/README.md:210–218`, at roadmap commit
`3447151dfdd449edaeffc55114ed3048dfce6f99`, requires all of the following for a Quillen
adjunction `adj : F ⊣ G`:

1. a named `adj.IsQuillenEquivalence` definition: the localizer morphism from the cofibrant
   objects of `C` to `D` induced by `F` is `IsLocalizedEquivalence`;
2. equivalence with the derived adjunction being an adjoint equivalence of categories;
3. equivalence with the direct adjunct criterion: for cofibrant `X : C` and fibrant `Y : D`,
   `f : F.obj X ⟶ Y` is a weak equivalence iff its adjunct `X ⟶ G.obj Y` is one;
4. equivalence with the derived unit/counit conditions: the derived unit is an isomorphism on
   localized cofibrant objects and the derived counit is an isomorphism on localized fibrant
   objects, corresponding to Hovey's replacement composites.

Hovey Definition 1.3.12 and Proposition 1.3.13 were read directly in the original PDF. The
relevant excerpt is preserved as `hovey-proposition-1.3.13.txt`. It confirms that the direct
adjunct criterion is the definition, while the replacement unit/counit conditions and derived
adjoint equivalence are the other equivalent forms. Corollary 1.3.16 is also preserved for its
reflection argument, but no extra reflection formulation is added beyond the roadmap label.
A theorem only about `LF.IsEquivalence`, only about derived unit/counit isomorphisms, or only
about the adjunct criterion is therefore incomplete.

The localizer must be a named `LocalizerMorphism` whose underlying functor is the restriction of
`F` from `CofibrantObject C` to `D`, with public commutation data to the source inclusion and `F`.
The derived adjunction may use the accepted `Quillen.derived`/`derivedAdjunction` API; its
left-derived functor should be identified with the localizer-induced functor by derived-functor
uniqueness rather than by definitional coincidence. Do not add properness, functorial resolutions,
accessibility or a stronger Quillen premise.

Current integrated base is `a28995accc9896c22d3b393ed2c8bed1aa355ca7`, containing upstream
`0bb1a10d622b69f3cce44c69d651ef7e03a8878b` and accepted local Brown, localization, Quillen,
fibrant-characterization and derived-adjunction results. Lean is 4.38.0-rc2 and Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Upstream/local scans found no
`QuillenEquivalence` declaration.

Fresh primary API evidence under `api/` found no `QuillenEquivalence`, localized-equivalence/
ModelCategory PR or Quillen-equivalence Intention. PR #63040 is our own basic Quillen dependency.
PRs #59134 and #59157 are specific simplicial-action results, and #64953 is unrelated
infinity-operad work. No matching ownership claim was found; related issue #7256 does not
explicitly list §2.2.1. No external write was made.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/quillen-equivalence`, `../verify-quillen-equivalence`: localizer/derived
  equivalence and replacement unit/counit route, identifying the localizer-induced functor with
  total left derived `F`, then proving the adjunct criterion;
- Direction B: `al/quillen-equivalence`, `../verify-quillen-equivalence-alt`: an adjunct-first /
  fully-faithful-plus-essential-surjectivity route, then the same named definition and all
  equivalences, not a copy of A's derived-only helper.

Both must expose the complete definition and all equivalences with public introduction/elimination
APIs and a concrete identity-adjunction example applying them. Run named builds, warning-fatal
replays, actual `long_lines.py`, exact-base scoped lint, native axioms and principal axiom reports.
No full verifier, push, PR, issue or comment is authorized. Disk after allocation is 41 GiB free;
the 15/10 GiB small-build start/floor rules apply.
