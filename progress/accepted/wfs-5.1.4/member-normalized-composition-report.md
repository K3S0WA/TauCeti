# Normalized Prop 4 composition from strict recognition

## Result

For every accepted object-identity `Presentation P`, this direction constructs

```lean
P.normalizedComposition H V U N e : Prop4.Composition N
P.normalizedAWFS H V U N e : AlgebraicWFS L R
```

when `N` is a raw Prop 4 right monad and `e` is an actual monad isomorphism from
the original adjunction monad to `N.toMonad`. Both operations are defined from the original
vertical identity and the accepted `Presentation.compositeAlgebra`, placed on exactly the carriers
required by `CompositionOps`, and transported with complete EM unit and associativity.

The final unconditional specialization is

```lean
P.topComposition H V U : Prop4.Composition P.identityConnectedData.topRightMonad
P.topAWFS H V U : AlgebraicWFS (⊤ : @MorphismProperty C H.toCategoryStruct) ⊤
```

The specialization uses the composite of the two genuine isomorphisms

```lean
P.identityConnectedData.isoNormalizedMonad.trans
  P.identityConnectedData.topRightMonadIsoNormalizedMonad.symm
```

No AWFS, lifting operation, presentability, accessibility, cardinal, arbitrary-class membership,
or extra comparison premise is introduced. The top-class choice is the accepted raw Prop 4
bookkeeping input, not a claimed realization of the original morphism classes.

## All required laws and cells

`normalizedComposition` has full structure, not pointed/copointed fragments:

- `id_comp`, via `normalizedLeftUnitCell` and complete round-trip algebra equality;
- `comp_id`, via `normalizedRightUnitCell`;
- `assoc`, via `normalizedAssocCell` and the actual original vertical associator;
- `vId`, via `normalizedIdentityCell` and the accepted `identitySquare_underlying` equation;
- `vCompOn`, via `normalizedCompositeCell`, using the strict inverse on both squares, their actual
  original vertical pasting, and the exact composite comparison isos.

`originalComposite` uses accepted `precompositeIso`, `compositeAlgebra`, and
`Algebra.ofCarrierIso`. Primary whole-arrow `precompositeIso` is retained; only computational
lemmas for its ordinary left/right components are new. The original monad is not incorrectly
treated as a `RightMonad`: normalization and the genuine monad iso are used instead.

## Genuine recovery

The accepted backward `Composition.toAlgebraicWFS` is applied only after all composition fields
are constructed. Exact results are

```lean
P.topAWFS_fact :
  (P.topAWFS H V U).fact = P.identityConnectedData.topFactorizationData

P.topAWFS_toMonad :
  (P.topAWFS H V U).toMonad = P.identityConnectedData.topRightMonad.toMonad

P.topAWFSMonadIsoNormalizedMonad :
  (P.topAWFS H V U).toMonad ≅ P.identityConnectedData.normalizedMonad

P.topAWFSMonadIsoOriginalMonad :
  (P.topAWFS H V U).toMonad ≅ P.adj.toMonad
```

The raw right monad is recovered by equality, with its full unit and associativity. The original
adjunction monad is recovered by a real monad isomorphism, not an ill-typed structural equality.
`topComposition_identity` and `topComposition_comp` expose the actual nullary and binary
operations downstream.

## Verification

Run `./verify-final.sh` in this directory. The clean replay passed all 19 entries of the actual
final import closure in dependency order, including plain-root modules and the ordinary consumer.
It checked `.olean.server` for every `module` source, warning-fatal compilation through the pinned
Tau Ceti wrapper, 100-column and 1250-line limits, prohibited constructs, and identical before/after
source hashes:

- Exact closure: 19 sources, 4,887 lines.
- Consumer: `StrictNormalizedCompositionConsumer.lean` exercises identity and binary computation,
  both unit laws, associativity, factorization, and monad recovery.
- All 15 axiom reports in `logs/final-StrictNormalizedCompositionConsumer.log` are exactly
  `[propext, Classical.choice, Quot.sound]`.
- Full hashes are in `logs/final-source.sha256`; before/after manifests match.
- Principal final source SHA256:
  `600b18897e213257152a1f0485ce05f8b6a2d61e38fdaf3043c0d3eb6a5925cd`
  for `AlgebraicStrictRecognitionNormalizedComposition.lean`.
- Ordinary consumer SHA256:
  `6b987a486c113bd15c7f3b3baf344290d32761cf20ecfa3e5a29b52e919eee0b`.

There is no PR-sized package or canonical receipt: the measured 4,887-line final import closure
exceeds 3,000 additions. The new scoped work itself is 2,267 lines including the consumer, but no
package claim is made from that separate subtotal.

## Explicit remaining gaps

This is the normalized composition/AWFS theorem, not full recognition back to the original
object-identity strict double category. The original-double comparison, the forward vertical
identity/composition equations, and the final strict double isomorphism remain outside this scoped
result and are not claimed. The comparison direction's conditional infrastructure is not used as a
premise here, and no premise has been hidden in `topComposition` or `topAWFS`.
