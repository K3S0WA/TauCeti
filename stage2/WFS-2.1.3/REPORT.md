# WFS §2.1.3: verified report

## Result

The following three declarations are fully proved in `AccessibleMiddleObject.lean`:

- `CategoryTheory.MorphismProperty.llp_rlpFactorizationData`
- `CategoryTheory.MorphismProperty.llp_rlpFactorizationData_Z_isAccessible`
- `CategoryTheory.MorphismProperty.exists_llp_rlpFactorizationData_isAccessibleZ`

The named data is exactly `SmallObject.functorialFactorizationData I I.smallObjectκ`, after deriving
`HasSmallObjectArgument` from the current TauCeti implementation of §2.1.1. The stronger auxiliary
`exists_isCardinalAccessible_llp_rlpFactorizationData_Z` gives a regular cardinal and
`IsCardinalAccessible` for the same `Z`; it is not an existential substitute for the named construction.

The inspected `#check @...` signatures in `logs/final-audit.log` show only the expected premises
`[IsLocallyPresentable.{w} C]` and `[I.IsSmall.{w}]`, with no uniform-cardinal,
coproduct-stability, presentability, or extra accessibility premises.

## Mathematical proof

1. `cellCoproduct` represents the source/target cell coproduct by representables and copowers.
   `cellCoproductIso` identifies it naturally with the exact `SmallObject` square coproduct.
   The old Sigma/Shrink/reindex failure was removed by using the exact evaluated representable
   index type, standalone injection computation, and `squareRepresentable_map`.
2. Both generator endpoints are made `κ'`-presentable. Each square coproduct is then
   `κ'`-accessible. The one-step middle functor is the pointwise pushout in
   `oneStepPushoutCocone`; `isColimitOneStepPushoutCocone` is checked by
   `functorObj_isPushout` at each arrow.
3. The whole one-step endofunctor is accessible. Its left projection is the preceding pushout;
   its right projection is handled by `Comma.fstSndJointlyReflectColimit`. The one necessary
   `change` is documented in the source: the right cocone is the original right cocone by definition.
4. `isCardinalAccessible_iterationFunctor_obj` proves accessibility of every stage by
   `SuccOrder.limitRecOn`: identity at the minimum, composition with the one-step functor at
   successors, and pointwise colimits at limits. `isCardinalAccessible_iteration` takes the final
   colimit; composition with `Arrow.leftFunc` gives the factorization's middle functor.
5. `exists_isCardinalAccessibleCategory_and_isCardinalPresentable` chooses one regular cardinal
   simultaneously for accessibility of the locally presentable category and for a small family of
   objects. Applying it to `I.toSet ⊕ I.toSet`, with left endpoints on one summand and right
   endpoints on the other, supplies the uniform parameter without adding a final premise.

An earlier left-projection-only induction was mathematically insufficient and was discarded:
accessibility of `G ⋙ Arrow.leftFunc` does not provide accessibility of `G`, which successor
composition needs. The source and log of the corrected full-stage induction are retained.

## Verification

Pinned toolchain: `leanprover/lean4:v4.37.0` (read from `lean-toolchain`).
The member-directory invocation requires `--repo ../../..`; without it the wrapper refuses before
running Lean because a member directory is not itself a TauCeti checkout. File arguments are
project-relative. No build was run in the main checkout.

Commands:

```text
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. \
  lake env lean .ultramath/smxrrypw2/m1/WFS-2.1.3/AccessibleMiddleObject.lean
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. \
  lake env lean .ultramath/smxrrypw2/m1/WFS-2.1.3/Audit.lean
sha256sum WFS-2.1.3/AccessibleMiddleObject.lean
```

- `logs/final-build.log`: exit 0, empty log, hence no warnings.
- `logs/final-audit.log`: exit 0, signatures and axiom reports, no warnings.
- Final source SHA-256: `f09fde40dfdec697fcb69ad74e4db2b97ea0fa2fe1acadb37b51c1bc163a87c8`.
- Source scan: no `sorry`, new `axiom`, `native_decide`, or `set_option`; no line exceeds 100 columns.
- All core target declarations, the uniformization lemma, one-step accessibility, stage accessibility,
  full iteration accessibility, and iteration-left accessibility depend only on
  `[propext, Classical.choice, Quot.sound]`, as printed in `logs/final-audit.log`.

`Audit.lean` is the final source with `#check @...` and `#print axioms` commands appended.
The earlier exact failing outputs and intermediate states remain under `logs/`, including the old
`baseline.log`, the repaired coproduct-naturality logs, and iteration-development logs.

## Non-vacuity and roadmap checks

`emptyToUnitMorphismProperty` is the `ofHoms` family on `PUnit` whose unique generator is the map
`PEmpty → PUnit` in `Type w` (the pinned Type-category `↾fun` wrapper is used). A compiling example
shows `(llp_rlpFactorizationData ...).Z.IsAccessible.{w}`. Its smallness is derived locally from the
generic `ofHoms` smallness instance; no prime or finite-index-only specialization of the target was made.

Deferred check: this example verifies accessibility for the roadmap's actual empty-to-singleton
generator, but does **not** prove the optional explicit one-step middle-object formula `X ⊔ Y`.
That concrete computation is not claimed. The main target has no unproved part.

## Quality pass

### Q1 — Mathlib duplicates: checked

Searched current pinned Mathlib for the target names and mathematical constructions. It supplies
`SmallObject.functorialFactorizationData`, representable/comma accessibility, and supporting colimit
APIs, but not the accessible-middle factorization theorem or the three exported declarations. The
existing `Functor.isCardinalAccessible_of_isLimit` concerns functors to `Type`; the arbitrary-target
pointwise-colimit helper is not a text duplicate. Supporting declarations reuse Mathlib's small-object,
pushout, coproduct, and well-order-continuity APIs instead of reproducing their mathematics.

Generic-home candidates: accessible-colimit helpers belong with `CategoryTheory.Presentable`;
uniform presentability belongs near `LocallyPresentable`; one-step and iteration accessibility belong
with `SmallObject`. The exported roadmap API is under `MorphismProperty`.

### Q2 — TauCeti duplicates, main, history, and open work: checked

At inspection time, live `tauceti/main` equalled the locally inspected revision
`56ba3b759ecb58aa601ae69eb88ca290a115dca3` (`logs/live-main-ref.log`). Exact-name and history
searches were empty (`logs/live-main-duplicates.log`). The roadmap has no Suggested declaration for
this clause, so `tauceti.py check` cannot resolve a target signature; its failed attempts are retained.

Targeted GitHub searches found zero hits for `llp_rlpFactorizationData`, zero open
`WeakFactorizationSystems` PRs, and zero open WeakFactorizationSystems Intention issues.
A broader `small object accessible factorization` search had two unrelated GeneralizedCohomology
hits (#59149 and #59134), not this construction. GitHub unauthenticated code-search was unavailable
(401), and the Ceramic web search returned 502; these limitations are not treated as proof of absence.
The live ref equality and local exact/content searches are the primary duplicate evidence.

### Q3 — Hypotheses: checked, with counterexamples

- `IsSmall.{w} I` is sufficient, not necessary. Let `I = ⊤` on `Type w`: it is not `w`-small.
  Nevertheless `I.rlp.llp` consists of all maps and `I.rlp` of bijections, and the factorization
  `f = f ≫ 𝟙` has accessible middle functor `Arrow.rightFunc`. This is the roadmap's all-set-maps
  example, so the conclusion does not imply smallness.
- `IsLocallyPresentable.{w} C` is also sufficient, not necessary. In the empty category take `I = ⊥`.
  It is small and a functorial factorization with accessible middle functor exists vacuously, while the
  category is not locally presentable (it lacks an initial object). This Q3 counterexample is stated
  mathematically and has not been separately formalized here.
- Regularity, endpoint presentability, and colimit assumptions occur only in the stronger helper
  signatures. They correspond to `IsCardinalAccessible`'s definition and its explicit proof route;
  the required three exported results derive all such parameters from local presentability and
  smallness rather than retaining them as premises.

### Q4 — Section variables: checked

The final no-warning build reports no unused-section-variable or overlapping-instance diagnostics.
The target signatures in `logs/final-audit.log` contain no accidental binders. The smallness instance
for the Type example is file-local and explained; no global typeclass workaround was introduced.

### Q5 — Proofs: checked

All proof blocks are at most 50 lines. The long construction is split into colimits, square
representables, coproduct comparison, one-step pushouts, stage induction, uniform presentability,
and short final corollaries. New definitions have public characterization APIs:
`cellCoproductObjIso`, `ι_cellCoproductObjIso_hom` and its `_assoc` form, `cellCoproductIso`,
`oneStepPushoutCocone`, `isColimitOneStepPushoutCocone`, and the cardinal-specific `Z` theorem.

## Remaining gaps

None in the required target. Only the optional explicit Type one-step `X ⊔ Y` computation is deferred,
as stated above. No source change in the main checkout or PR is inferred from this standalone result.
