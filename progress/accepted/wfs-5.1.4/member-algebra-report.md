# Backward Bourke--Garner Proposition 4 (algebra direction)

## What is proved

`AlgebraicProp4.lean` takes a fixed functorial factorization `F`, a monad `M` extending its pointed second factor, and an actual associative/unital/vertically natural composition law on full `M`-algebras. It constructs a genuine `AlgebraicWFS` on the same morphism-property parameters. No comonad, AWFS, accessibility, local-presentability, or cardinality input is used.

The comultiplication is not postulated. `Composition.freeToComposite` freely extends `(LLf,1)` into the composite of the two free algebras, and `Composition.comultiplicationComponent` takes the resulting square `Lf → LLf`. Two free-algebra comparisons prove naturality. Target-collapse pastings prove the counit laws, and comparison of left/right triple composites proves coassociativity.

The canonical distributivity square has left component `δ.f.right` and right component `μ.f.left`. Its naturality and point/copoint laws follow from those equations. The two higher laws share `distributivity_middle`: one path is multiplication followed by free extension; the other is free extension at `Rf`, then `RΔf` pasted with multiplication at `f`, then multiplication at `Lf` pasted with identity. Freeness identifies the two paths. Their other projections reduce to monad associativity and comonad coassociativity.

The exported construction is `Composition.toAlgebraicWFS`, with
`toAlgebraicWFS_toMonad : D.toAlgebraicWFS.toMonad = M.toMonad`.
The concrete identity-left instance in `AlgebraicProp4Nonvacuity.lean` supplies an independent monad/composition witness using only raw factorization and multiplication/law data, not an AWFS input. `Prop4Consumer.lean` uses the public construction, fields, elimination API, and concrete witness as ordinary imports.

## Deliberate remaining step

This is the completed backward Prop4 AWFS extension, **not** full Theorem 6 recognition. I did not yet prove that the vertical composition induced by the reconstructed AWFS is the original input composition, nor did I transport this construction through strict monadicity and Prop5 normalization from an object-identity concrete double category. No object-identity premise is weakened and no EM equivalence is treated as an explicit isomorphism over `Arrow C`. The exact remaining glue is that induced-composition/comparison theorem and the strict-monadic input transport.

## Verification

All modules are built warning-fatally with the repository-pinned Lean 4.37 toolchain using `python3 .skill/tauceti-contribute/scripts/tauceti.py --repo ROOT lake env ...`. `logs/final-*.log` records the clean final replay of the hashed sources. `Prop4Audit.log` and `Prop4Consumer.log` contain axiom reports only for `propext`, `Classical.choice`, and `Quot.sound`. `final-source-manifest-before.sha256` and `final-source-manifest-after.sha256` cover the exact replayed source bytes.
