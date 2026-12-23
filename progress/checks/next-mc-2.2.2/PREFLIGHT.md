# ModelCategories §2.2.2 preflight — closure of Quillen equivalences

Canonical `ModelCategoryTheory/ModelCategories/README.md:215–220`, at roadmap commit
`3447151dfdd449edaeffc55114ed3048dfce6f99`, requires for composable Quillen adjunctions
`adj₁ : F ⊣ G` and `adj₂ : H ⊣ I`, with `adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G`, all three cases of
**two out of three**:

1. if `adj₁` and `adj₂` are Quillen equivalences, so is the composite;
2. if `adj₁` and the composite are Quillen equivalences, so is `adj₂`;
3. if `adj₂` and the composite are Quillen equivalences, so is `adj₁`.

It also requires the identity clause: the identity adjunction between two explicit model-structure
terms with the same weak equivalences, when it is Quillen, is a Quillen equivalence. Keep both terms
and their equality explicit; do not silently collapse them to one arbitrary model category. The
identity clause follows from the accepted direct adjunct criterion because identity maps and their
identity adjuncts have identical weakness.

For composition, the accepted `isLeftDerivedFunctor_totalLeftDerived_comp_of_preserves` gives the
composite derived pair, and derived-functor uniqueness identifies it with the canonical derived
functor of the composite. Equivalence of categories then gives all three cases. An independent
implementation may work at the restricted-localizer level instead of invoking this derived
composition theorem. A composition-only theorem without the two cancellation cases is incomplete.

Current integrated base is `82babaada0e0c062956479a137ddd6d24ec065a3`, containing upstream
`0bb1a10d622b69f3cce44c69d651ef7e03a8878b` and accepted local Brown, localization, Quillen,
fibrant, derived-composition and Quillen-equivalence results. Lean is 4.38.0-rc2 and Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Upstream/local scans found no composite
Quillen-equivalence declaration.

Fresh primary API evidence under `api/` found no two-out-of-three or `isQuillenEquivalence comp`
PR and no Quillen-equivalence Intention. PR #63040 is our own basic Quillen dependency. The other
hits are the already reviewed specific simplicial-action and infinity-operad results, not this
closure theorem. Related issue #7256 does not explicitly list §2.2.2, so the target is unclaimed.
No external write was made.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/quillen-equivalence-closure`, `../verify-quillen-equivalence-closure`: canonical
  total-derived composition and uniqueness, all three cancellation cases, and the identity clause
  by the direct adjunct criterion;
- Direction B: `al/quillen-equivalence-closure`, `../verify-quillen-equivalence-closure-alt`:
  restricted-localizer composition/counit route independent of the canonical derived-composition
  theorem, then the same identity clause without duplicating A's proof.

Both must cover all three cases and the explicit two-model-structure identity clause, with public
APIs and a concrete identity consumer applying them. Run named builds, warning-fatal replays,
actual `long_lines.py`, exact-base scoped lint, native axioms and principal axiom reports.
No full verifier, push, PR, issue or comment is authorized. Disk after allocation is 39 GiB free;
the 15/10 GiB small-build start/floor rules apply.
