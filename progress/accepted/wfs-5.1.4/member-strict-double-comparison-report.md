# Scoped original-double-category comparison

## Status

The strict double-category comparison is proved **conditionally on the normalized composition and its
two raw forward comparisons**. Full recognition is not claimed while those inputs remain to be
constructed by direction 1. The result is not a generic monadicity equivalence and does not discard
any strict-double or Eilenberg--Moore law.

For a concrete presentation `P` and a genuine composition
`Q : Prop4.Composition P.identityConnectedData.topRightMonad`, the module defines

```lean
P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp :
  StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS)
```

The arguments `hid` and `hcomp` compare `P.forwardVertical` with the reconstructed identity and
vertical composite, respectively. The theorem constructs both full strict double functors and proves
both equalities of composites with the identity double functor. Its cells, horizontal and vertical
identities, horizontal and vertical pastings, and all boundary transports are retained.

The original concrete functor is recovered exactly:

```lean
(P.strictDoubleIsoOfVerticalLaws H V U Q hid hcomp).hom.comp
  (AlgebraicWFS.forgetful Q.toAlgebraicWFS) = U
```

The forward object map also satisfies `hom.obj a = a` by `P.obj_eq a`. This object equation is only
an auxiliary statement, not the claimed recognition proof.

## Integration interface

`forwardVertical_id_of_comparison` and `forwardVertical_comp_of_comparison` reduce `hid` and `hcomp`
to the raw equations

```lean
P.comparisonVertical H V U (VerticalArrow.id X) = Q.id (U.obj X)
```

and

```lean
P.comparisonVertical H V U (edgeArrow H V (edgeComp V f g)) =
  Q.vcomp (P.comparisonVertical H V U (edgeArrow H V f))
    (P.comparisonVertical H V U (edgeArrow H V g)).
```

The accepted Prop4 round trip upgrades those equations to the reconstructed AWFS. No AWFS is supplied
as an input: `Q.toAlgebraicWFS` is the output of the accepted `Composition.toAlgebraicWFS`.

## Mathematical proof

1. `MonadTransport.lean` transports full algebras and morphisms along monad isomorphisms. It proves
   both strict inverse equalities of complete algebra structures and preserves underlying squares.
2. `VerticalReindex.lean` reindexes total vertical arrows and squares. Reindexing an arrow along
   endpoint equalities returns the original total-arrow object. A reindexed square is
   heterogeneously the original square.
3. `ForwardComparison.lean` applies the actual strict EM comparison, transports through both genuine
   monad isomorphisms, and forms the exact-arrow algebras for the normalized Prop4 monad. The forward
   object map is `U.obj` and its horizontal map is `U.hMap`, avoiding any false definitional object
   normalization. Every target cell law follows from uniqueness of an algebra cell at fixed
   boundaries.
4. `InverseComparison.lean` uses the actual strict inverse and both monad round trips. It proves
   `rightMonadComparisonAlgebra_inverseVertical` for complete bundled algebras and both strict
   vertical round trips. `inverseVerticalArrow_forward` is an equality of total vertical arrows.
5. `StrictIsoComparison.lean` proves inverse identity and composition by cancellation against the
   forward comparisons, transports squares through the strict inverse, and reindexes their
   boundaries. It also proves `cell_eq`: original cells at a fixed boundary are unique by strict EM
   faithfulness. This gives every original cell-pasting law and both strict inverse equalities.

## Remaining obligation

Direction 1 still needs its concrete normalized `Q` and the raw identity/composition equations above.
Until they are supplied, this is a checked strict-double-isomorphism bridge, not a completion of
WFS §5.1.4. Once supplied, no additional recognition or comparison premise is needed by the bridge.

## Verification

Run `./verify-scoped.sh`. Its last clean replay rebuilt these 24 modules in dependency order:

```text
AlgebraCarrierIso
CodomainRecognition
MonadicIdentityConnectedData
VerticalArrowCategory
AlgebraicStrictRecognitionCells
AlgebraicClovenRight
AlgebraicProp4
AlgebraicStrictRecognitionFactorization
AlgebraicStrictRecognitionComposition
AlgebraicAlgebraDouble
AlgebraicAlgebraComposition
AlgebraicAlgebraLaws
AlgebraicAlgebraDoubleCells
AlgebraicAlgebraReconstruction
AlgebraicProp4RoundTrip
UnderlyingSquares
AlgebraicAlgebraDoubleCategory
AlgebraicAlgebraDoubleForgetful
MonadTransport
VerticalReindex
ForwardComparison
InverseComparison
StrictIsoComparison
StrictIsoConsumer
```

The replay used the pinned Tau Ceti wrapper, warnings fatal, actual accepted source paths, and clean
`outputs/scoped/lib/lean`. All required `.olean.server` artifacts exist. The ordinary consumer
exercises the exact strict-isomorphism and concrete-recovery statements. Fourteen axiom reports each
contain exactly `propext`, `Classical.choice` and `Quot.sound`. Before/after source manifests are
identical. See `logs/scoped-replay.stdout` and `logs/scoped/`.

The exact selected import-closure source line sum is **6,416**. Therefore this is not presented as a
PR-sized package, a canonical receipt, or a claim that one exists.

Current helper hashes:

```text
db4c185155e19b944dee5cb0e7287a50e3f6a8e1a48740b64d55028cb8150a6c  ForwardComparison.lean
4ef643049f76fdb234d8cf5c679c67efecaa68d59e0341d9991fc4118bcc18dc  InverseComparison.lean
894ade0a7b6c02b67ce73ddf471f436cecdd281e78b1ec4c35d2ede9a41afad3  MonadTransport.lean
23784cf478958b9243b0fbba7e872553b5dbbc9aeda6b50e58c204993754f6c9  StrictIsoComparison.lean
4ca6a7e0349d62529a99582764d4dfdc4102426164e54db4ae872a6dbfb88251  VerticalReindex.lean
```
