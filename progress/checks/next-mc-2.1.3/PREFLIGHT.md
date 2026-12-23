# ModelCategories §2.1.3 preflight — the derived adjunction

Canonical `ModelCategoryTheory/ModelCategories/README.md:196–201` and
`Suggested.lean:115–131`, at roadmap commit `3447151dfdd449edaeffc55114ed3048dfce6f99`,
require for `adj : F ⊣ G` with `[IsLeftQuillen F]` and localizations `LC`, `LD`:

1. actual `LF` and `RG` with a left derived pair `α` for `F ⋙ LD` and a right derived pair `β`
   for `G ⋙ LC`;
2. an adjunction `adj' : LF ⊣ RG`;
3. the exact compatibility equations
   `adj'.unit.app (LC.obj X) ≫ RG.map (α.app X) =
      LC.map (adj.unit.app X) ≫ β.app (F.obj X)` and
   `LF.map (β.app Y) ≫ adj'.counit.app (LD.obj Y) =
      α.app (G.obj Y) ≫ LD.map (adj.counit.app Y)`.
   A mere existence of adjoint functors, or an adjunction with unrelated unit/counit, is incomplete.

Mathlib's `Adjunction.derived` supplies exactly this construction and the `derivedη_fac_app` and
`derivedε_fac_app` equations. Its two required absolute-composition instances follow directly from
accepted `isLeftDerivedFunctor_comp_of_isLeftQuillen` and
`isRightDerivedFunctor_comp_of_isRightQuillen`. Canonical `totalLeftDerived`/`totalRightDerived`
exist from the accepted Quillen theorems. Do not prove a new derived-functor existence or build an
unrelated adjunction by hand.

Current integrated base is `c4dbf14f1b9928eb6e4e69b96b3cadb125523ef6`, containing upstream
`27e94fcf6131626839d1fdb32e3742e947da0e73` and accepted local Quillen/derived-functor results.
Lean is 4.38.0-rc2 and Mathlib is `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
Upstream and local scans found no `exists_derived_adjunction` or `derivedAdjunction` declaration.

Fresh primary API evidence under `api/` found no exact-name or `Adjunction.derived`/ModelCategory
PR and no derived-adjunction Intention. PR #63040 is our own basic §2.1.1–2.1.2 Quillen dependency
and changes only `Quillen.lean`, not this target. Related issue #7256 does **not** explicitly list
§2.1.3, so no ownership collision is asserted; the target is unclaimed and no external write was
made.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/derived-adjunction`, `../verify-derived-adjunction`: direct canonical total
  derived functors and `Adjunction.derived`, with the roadmap existence corollary;
- Direction B: `al/derived-adjunction`, `../verify-derived-adjunction-alt`: a named general
  absolute-pair derived-adjunction construction and class/equation API, then the same canonical
  specialization and existence corollary, explicitly using `Adjunction.derived'` where useful to
  expose the unit/counit construction.

Both must prove the exact two compatibility equations and provide an ordinary-import concrete
identity-adjunction consumer with actual canonical derived pairs. Run named builds, warning-fatal
replays, actual `long_lines.py`, exact-base scoped lint, native axioms and principal axiom reports.
No full verifier, push, PR, issue or comment is authorized. Disk after allocation is 46 GiB free;
the 15/10 GiB small-build start/floor rules apply.
