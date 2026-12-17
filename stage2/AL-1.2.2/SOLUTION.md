# AL-1.2.2 equifier closure — complete solution

## Source and declarations

`Equifier.lean` is a drop-in replacement for canonical `TauCeti/CategoryTheory/Presentable/Equifier.lean`, preserving §1.2.1 and adding only §1.2.2:

```lean
instance equifier_isClosedUnderIsomorphisms {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    (equifier φ ψ).IsClosedUnderIsomorphisms

lemma mem_equifier_of_isColimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cocone D}
    [PreservesColimit D F] (hc : IsColimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt

lemma mem_equifier_of_isLimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cone D}
    [PreservesLimit D G] (hc : IsLimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt
```

It also gives the canonical `IsClosedUnderColimitsOfShape J` and `IsClosedUnderLimitsOfShape J` instances under respectively `PreservesColimitsOfShape J F` and `PreservesLimitsOfShape J G`. The shape instances are proved from the explicit co/cone lemmas.

Repleteness cancels `F.map e.hom` and applies both naturality squares. Colimit closure applies `(isColimitOfPreserves F hc).hom_ext`, rewrites each mapped leg by naturality, then uses `hD`. Limit closure dually uses `(isLimitOfPreserves G hc).hom_ext`. No opposite-functor preservation, global existence, cardinal, accessibility, or smallness premise appears. No creation claim or later §1.2.3–§1.2.5 result is made.

A compiled example transports `A.str = 𝟙 A.a` across an isomorphism of `Endofunctor.Algebra (𝟭 (Type u))`; its structure-map transformation is natural by `f.h`. Existing identity/top and fixed-point characterizations remain intact.

## Verification

- `final-compile.log`: actual pinned Lean 4.37 command and `LEAN_EXIT=0`, with no compiler diagnostics.
- `final-audit.log`: exact full `@` signatures and `#print axioms` for all five principal declarations; every axiom set is exactly `[propext, Classical.choice, Quot.sound]`.
- Final source SHA-256: `6861fa6373c2ac8ad942b0b0fba1a7333f8d2838a00f3610f469e5d96681e91a`.
- The final source has no `sorry`, new axioms, `native_decide`, `set_option`, `nolint`, meta code, or transport/cast repair.

This is standalone pinned elaboration only, not a repository build, scoped PR verification, external CI, or review approval. Main checkout and git refs were not modified.

## Supporting records

- `MATH.md`: ordinary mathematical proofs and exact scope.
- `Outline.lean` plus `outline.log`: retained development-only admitted outline; it is not the deliverable.
- `REVIEW.md`: Q1–Q5, API, examples, and verification boundaries.
- `Q3_COUNTEREXAMPLES.md`: explicit nonempty binary co/product models showing preservation is necessary, plus models for `hc` and `hD`; clearly marked as ordinary mathematics rather than separately compiled Lean.
- `DUPLICATES.md`: pinned Mathlib, upstream, history, open-PR/web searches and their limitations; no same-content implementation found.
- `FAILURES.md` and `direct-proofs*.log`: exact failed naturality rewrites and resolution by a single `Functor.const_obj_obj` normalization, with no `eqToHom`/`erw`/`HEq` loop.
- `Equifier.prior.lean`: exact starting canonical source.
