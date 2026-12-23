# ModelCategories §1.3.1 preflight — deriving bifunctors on cofibrant pairs

Canonical `ModelCategoryTheory/ModelCategories/README.md:149–169`, at roadmap commit
`3447151dfdd449edaeffc55114ed3048dfce6f99`, requires for model categories `C₁`, `C₂` and a
bifunctor `F : C₁ ⥤ C₂ ⥤ E`:

1. if each `F(X, −)` and `F(−, Y)` satisfies Brown's restricted preservation hypothesis for
   cofibrant `X`, `Y`, then the product of the cofibrant localizer morphisms derives the uncurried
   functor followed by `L_E`;
2. the postcomposed bifunctor has a left derived bifunctor;
3. any candidate `(LF, α)` is a left derived bifunctor exactly when `α` is an isomorphism at every
   pair of cofibrant objects. Existence alone does not express “computed on pairs of cofibrant
   objects”; the cofibrant-pair characterization is mandatory.

Brown's hypothesis retains arbitrary `F`, `W_E.ContainsIdentities`, two-out-of-three and a genuine
localization `L_E`. Do not strengthen to a two-variable Quillen adjunction or assume that all
objects/maps are cofibrant/weak equivalences. Mathlib's
`LocalizerMorphism.prod`/`IsLeftDerivabilityStructure` and `Functor.IsLeftDerivedFunctor₂` supply
the definitions. Current upstream already contains
`LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`, so the queue's old “absent upstream” note
is stale; accepted local Brown supplies the remaining §1.1.1 dependency.

The direct mathematical input is a product morphism `(f₁, f₂)`. Factor it into one-variable steps
`(𝟙, f₂)` and `(f₁, 𝟙)`, apply the corresponding Brown hypothesis at each step, and use identity
containment/two-out-of-three in `W_E`. An independent implementation may first package the two
fixed-variable Derives witnesses and assemble the product result via functoriality/naturality.

Current integrated base is `fba1d1f3e8742a9d5fe4b0307d90b341a9df23c2`, containing upstream
`5bfb6b7ff5fb7804c4e02463a0f4598899a7fdb2` and accepted local Brown/derived-functor results.
Lean is 4.38.0-rc2 and Mathlib is `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

Fresh primary API evidence under `api/` found no `IsLeftDerivedFunctor₂`/`ModelCategory`, derived-
bifunctor/model or two-variable Intention collision. The one broad PR hit #59133 is explicitly
GeneralizedCohomology spectra work with six unrelated files. Own #7256 explicitly lists Part
ModelCategories §1.3.1 and is assigned K3S0WA. No external write was made.

The README's two Checks must not disappear silently. A concrete cochain-complex consumer covers
the positive all-cofibrant non-vacuity setting. The negative/dual `Hom(ℤ/2, −)` right-derived check
requires separate right-derived theory outside this target's Needs and is deferred explicitly.
The second Check belongs to MC §1.2.1's two distinct set structures and remains deferred for the
same reason recorded there; it is not used as evidence for this bifunctor theorem.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/model-category-two-variable`, `../verify-model-category-two-variable`: direct
  product-arrow factorization and cofibrant-pair criterion;
- Direction B: `al/model-category-two-variable`, `../verify-model-category-two-variable-alt`:
  fixed-variable Derives packaging and product assembly by functoriality/naturality.

Both must expose the product Derives witness, `HasLeftDerivedFunctor₂`, the cofibrant-pair iff, and
an ordinary concrete consumer with actual canonical derived pairs. Run named builds, warning-fatal
replays, actual `long_lines.py`, exact-base scoped lint, native axioms and principal axiom reports.
No full verifier, push, PR, issue or comment is authorized. Disk after allocation is 49 GiB free;
the 15/10 GiB small-build start/floor rules apply.
