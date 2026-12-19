# Strict-recognition composite carrier isomorphism

## Checked result

`Presentation.precompositeIso` is now defined with exactly the requested type

```lean
CIso H ((totalArrowFunctor (D := D) H V U).obj
  (@precomposite C H V D U F P a b hab))
  (@compositeArrow C H V D U F P a b hab)
```

for the original variables and the unchanged `precomposite` and `compositeArrow` definitions.
There is no added hypothesis or alternative comparison premise. The original vertical pasting is
unchanged. `Presentation.compositeAlgebra` is also defined, using `Algebra.ofCarrierIso` and this
isomorphism, and its carrier is the exact original `compositeArrow` by `rfl`.

This is a scoped solution of the §5.1.4 carrier-isomorphism and composite-algebra obligations. It
is not a construction of an AWFS or a proof of the full recognition/comparison theorem.

## Proof

1. `rawComposite H h` packages any two ordinary arrows and a midpoint equality as exactly the
   ordinary composite already used by `compositeArrow`.
2. `rawComposite_congr` has four unrelated arrow variables, two arrow equalities, and the two
   corresponding midpoint equalities. After eliminating the equalities between the *generic*
   arrows, the two raw composites are definitionally equal (proof irrelevance identifies the
   midpoint equality proofs). The instantiation site performs no elimination on a carrier
   equality whose proof type contains an inverse object.
3. `vMap_cast` proves that `U.vMap` sends `Vcast` to the ordinary equality cast. Its only equality
   elimination is again on generic objects; at `rfl` the result is `U.vMap_id`. This avoids using
   `StrictDoubleFunctor.vFunctor` altogether.
4. `total_precomposite_raw` identifies the value of the explicit total vertical-arrow/square
   functor on the original `precomposite` with the raw composite of the two structured carriers.
   After exposing the definitions, `U.vMap_comp` twice and `vMap_cast` close the equality by
   `rfl`. No associativity or `eqToHom_trans` normalization is used.
5. `precompositeIso` applies `rawComposite_congr` to the two existing `inverseCarrier` equalities,
   composing this whole-arrow equality with `total_precomposite_raw`. `CategoryTheory.eqToIso` of
   the resulting equality has exactly the required `CIso` type. Thus there is no remaining
   piecewise square and no cancellation loop.

The ordinary-import consumer states the exact `CIso` again, obtains `compositeAlgebra`, and
checks its exact carrier by `rfl`.

## Replay

Run from this directory:

```text
./verify-final.sh
```

The last replay printed:

```text
PASS AlgebraCarrierIso
PASS AlgebraicStrictRecognitionCells
PASS AlgebraicStrictRecognitionFactorization
PASS AlgebraicStrictRecognitionComposition
PASS StrictRecognitionConsumer
PASS hashes, line caps, forbidden constructs, and 14 exact axiom reports
```

It rebuilds into fresh `outputs/final/lib/lean`, in dependency-first order, using the pinned
Tau Ceti wrapper and `lean -DwarningAsError=true`. The accepted/configuration overlay is linked
only after the local root carrier module has been rebuilt; `.olean.server` files are included.
The target `Composition.olean` and `.olean.server` are regular files in that local output tree.
The four target build logs are empty. `logs/final-StrictRecognitionConsumer.log` retains all
axiom reports. In particular, the reports for `total_precomposite_raw`, `precompositeIso`, and
`compositeAlgebra` are each exactly:

```text
[propext, Classical.choice, Quot.sound]
```

All final Lean sources are at most 1,250 lines and 100 columns, and pass the prohibited-construct
check. `logs/final-source-before.sha256` and `logs/final-source-after.sha256` are identical.

Final hashes:

```text
c623e2d991d3fc800626300eb6cdaeac5c21179f6a43dff17ba21b8908493b1c  AlgebraCarrierIso.lean
7712ed61281ed2603bdb94777f1090cf7679f67b59bb429813f270b17ddf3c04  AlgebraicStrictRecognitionCells.lean
bea4056fdfafd764772bec462d6e6bbb372e6943d8552ea46238c99a82acc324  AlgebraicStrictRecognitionFactorization.lean
a0523c77f4f28f9ef90858900efe022f818c4836fbcb1e457ab32d3f39e3fc2f  AlgebraicStrictRecognitionComposition.lean
a4fbd3d70b1e0d99a3cedf684af64380ca11e1ef028795a77d1c73c702656a21  StrictRecognitionConsumer.lean
```

The supplied failed source and raw failed log are retained unchanged as
`AlgebraicStrictRecognitionComposition.failed-01.lean.txt` and
`logs/AlgebraicStrictRecognitionComposition.failed-01.log`. No old member source, canonical
TauCeti source, published branch, issue, or pull request was edited.
