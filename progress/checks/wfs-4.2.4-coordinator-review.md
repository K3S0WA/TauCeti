# WFS §4.2.4 coordinator review

## Exact generated-system content

The source asks for the right-lifted system along `F ⊣ U`, with `U : C ⥤ M`, to be generated
by `I.map F`, with `F : M ⥤ C` the left adjoint and both categories locally presentable.
The public class identity is exactly
`I.rlp.inverseImage U = (I.map F).rlp`. The corresponding right-lifted pair has its left
lifting class on the left and inverse image on the right, in that order.

`rightGeneratedPair_eq` identifies precisely

```lean
rightLiftedPair I.rlp U = ((I.map F).rlp.llp, (I.map F).rlp).
```

`isWeakFactorizationSystem_rightGenerated` proves the mapped-generated pair is a WFS, and
`isWeakFactorizationSystem_rightLifted_of_isSmall` proves the same result on the inverse-image
pair. `hasFactorization_rightGenerated` provides actual small-object factorizations, not a mere
class containment, existential proof or supplied functorial factorization assumption. The two
source assumptions `IsLocallyPresentable.{w} M` and `IsLocallyPresentable.{w} C` plus
`I.IsSmall.{w}` and the explicit `adj : F ⊣ U` are present throughout; no AWFS/accessibility,
endpoint-presentability, chosen cardinal or extra factorization premise is smuggled in.

## Class and small-object construction

`rlp_isoClosure` is a new reusable helper: both inclusions are discharged by antitonicity of the
right lifting operator and by transporting a square lift through an isomorphism of left maps,
using the existing `HasLiftingProperty.iff_of_arrow_iso_left` helper. This genuinely handles
isomorphism closure rather than making no extra assumptions tacitly about `rlp`.

`Adjunction.rlp_map` rewrites `map_eq_isoClosure` with that helper and the accepted
`Adjunction.rlp_strictMap`, yielding `(I.map F).rlp = I.rlp.inverseImage U`.
`rightGenerated_rlp` takes the symmetric source orientation. The named proof of ordered pair
equality applies `llp` to the first component and the same right-class identity to the second;
it does not silently swap the dual pair or replace `map` by `strictMap`.

The actual SOA construction uses `I.IsSmall` to obtain `isSmall_strictMap (I.strictMap F)`.
It then applies accepted `llpRlpFactorizationData (I.strictMap F)` (not the general missing
upstream proof under a fabricated instance) under local presentability of `C`. The equality
`(I.strictMap F).rlp = (I.map F).rlp` is witnessed by composing the strict-adjunction identity
with the mapped-adjunction identity. `FunctorialFactorizationData.ofLE` transports that named
factorization to the exact mapped-generated pair. `rightGeneratedFactorizationData_Z/i/p` prove
by `rfl` that the middle functor and two transformations are precisely the strict-image
small-object data; only the factor-class membership proofs change.

`hasFactorization_rightGenerated` packages that named data. The generated WFS is assembled from
`rlp_llp_rlp`, the definitional `llp` identity, and that factorization. The inverse-image WFS
rewrites only with the proved right-class equality. This is why no unjustified `IsSmall (I.map F)`
instance is asserted: SOA applies to the small strict image, while image closure preserves the
right lifting class. That is an honest alternative to treating `map` and `strictMap` as
definitionally interchangeable. Both source local-presentability premises stay in place.

The concrete examples are public declaration-level checks. In the empty-to-singleton generator on
`Type 0` and identity adjunction, the strict-image smallness and the equality to generator map's
isomorphism closure are explicit, as are the named middle/factor computations. The nonidentity
`Bool ⟶ PUnit` map belongs to the generated right class by a constructed lift selecting `false`.
It is proved not to belong to the generated left class: combined with its right-class membership,
it would have a self-lift and therefore be an isomorphism, contrary to evaluation at two distinct
booleans. The computed factorization for that nonidentity arrow satisfies `i ≫ p = boolUnit`
and the two corresponding class memberships. The broader right-lifting-groups example is
explicitly deferred; no group classification result is claimed from this Bool example.

## Source comparison / Q1–Q5

Q1: pair order and functor orientation match the source and the accepted §4.1.1
`rightLiftedPair I.rlp U`. Equality of the generated rlp-classes does not get confused with
containment of strictMap or with generated llp classes in a different order. Both source LP premises
and small generating premise remain explicit at their `w`.

Q2: the helper keeps its accepted imports. The generated module imports the modified helper,
`RightLifted`, and accepted small-object factorization; the checks import only the generated module.
No cycles or `import all`. The external axiom replay has 30 reports, all only
`propext`, `Classical.choice`, `Quot.sound`. Details: `wfs-4.2.4-axioms.log`.

Q3: `adj` is retained for adjunction transposition; `I.IsSmall` directly feeds strict-image
smallness; `IsLocallyPresentable.{w} C` feeds SOA. `IsLocallyPresentable.{w} M` is required by the
source but is not consumed by this particular construction. **Declined** any hypothesis-minimizing
change, with no claim that this premise is mathematically necessary in every formulation. There
is no invented base WFS parameter, alternate enclosing property, `IsSmall (I.map F)` requirement,
or AWFS/functorial-factorization premise beyond the new construction.

Q4: independent object/morphism universes remain, with common size `w` only where source smallness
and local presentability require it. No cardinal or accessibility leak. New adjoint instances and
global witness declarations are absent; all adjoint and SOA witnesses in examples are local.

Q5: named data appears before short WFS corollaries, with public `Z/i/p` and concrete
`Z/i/p/fac/hi/hp` eliminators. Module headers/docstrings impose mathematical statements only,
not process notes. There is no sorry, new axiom, native_decide, set_option, `#print`, HEq, eqToHom
or erw in a canonical module. External audit files instead hold signatures and axiom reports.

## Both accepted reports: author and f/r integration

Run `smxt46mha` ended solved. One direction produced the class identity and complete generated
construction; the other performed factorization/integration/adversarial review. It did not claim
an unrelated alternative algorithm. The two integration/source hashes are the same for both
reports, and every cited mathematical item was independently replayed. The helper's accepted
base is preserved and the two helper lemmas are its only additions.

`RightGeneratedChecks.lean` derives all class computations for the concrete empty-to-singleton
family and reuses real accepted factorization rather than an opaque proof with guessed fields.
Early failures (lift-direction boxes, imported module-resolution, universe codomain and dependent
Boolean checks) are retained as rejected versions, not accepted outputs. One stage had no goal
left after a successful extension, not an unsolved mathematical statement.

## Lint correction for the retained M premise

The first full scoped verifier `fb88781743` passed build, test and all 163 axiom checks but failed
lint because `[IsLocallyPresentable.{w} M]` was unused in `rightGeneratedFactorizationData`.
That warning is in `wfs-4.2.4-lint-failed-receipt.json` and `...-lint-failed.log`.

`163e484554` names the implicit instance `_hM` and documents in the declaration that it is
retained exactly to match the source, although SOA is applied to `C`. This is an explicit naming
correction fulfilling the source requirement, not premise deletion, turning it into a data
pre-premise or `set_option` linter suppression. The new hash of `RightGenerated.lean` is
`518fe23f9091d3f1eea9ee50d9e2458b0c40579f4c5a03514a52699b82b3042c`.

That modified source was independently rebuilt through the complete generic module, concrete
empty-to-singleton factorization, and all 30 external axiom reports. All still use only the
permitted three axioms. Its body has explicit intro/elimination for the generator of interest and
the usual published data and fields.

## Scope and passing verification

The isolated verifier contains seven source modules with 1,204 additions against upstream
`7c1dc625ec`. The existing modified `LiftingProperty.lean` is explicitly included, as are real
accepted small-object/colimit dependencies and `RightLifted`. `SmallObject/WeakFactorizationSystem`
is not imported by this target and is not needlessly added. Earlier rough module-count estimates
were superseded by direct recursive import inspection.

All seven source files, including that modified helper, are byte-for-byte identical to canonical
and isolated head `8e77c468ecae965f8e133f4e343b336cbad4f13d`. This identity was rechecked after
the passing verifier completed.

The final [receipt](wfs-4.2.4-receipt.json) has `ok:true`, `complete:true`, `dirty:false`, all
six steps passing, and exact head/base/file list. `wfs-4.2.4-verify.log` is the actual output:
**ALL LOCAL CHECKS PASS**, build 43s, test 39s, lint 200s; 163 declarations with zero axiom
violations and all 73,926 module-system declarations. This is a pinned, scoped local check,
not upstream CI or reviewer acceptance.

The richer §5.1 group/algebraic factorization work is a separate proof target. Its source has not
been incremented into this receipt or hidden as a consequence of the Bool fixture. Next target
is `smxt5zg93`, taking 2 Kimi members/200 steps/360 minutes for the full `AlgebraicWFS` bundle
and identity-left public witness. Altered library/source commits and all earlier failed receipts
are preserved independently in the program reports.
