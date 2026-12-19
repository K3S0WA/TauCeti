# WFS 5.1.4 — coalgebra distributivity reconstruction

## Result

The new module `src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4Distributivity.lean`
continues the accepted `FactorizationComonad`/`VerticalComposition` development without copying
or modifying it. With no AWFS or lifting-operation premise, it constructs the canonical central
transformation, proves all four `AlgebraicWFS` distributivity equations, and assembles
`VerticalComposition.toAlgebraicWFS`. It also proves exact recovery of the input EM comonad and of
the reconstructed second-factor monad.

No assigned coalgebra step remains. Original strict-comonadic input transport and the algebra
induced-composition round trip were not attempted; those are separate obligations.

## Mathematical argument

Write `d f = (K.δ.app f).right` and `m f = multiplicationRight V f`. The component
`distributivityComponent V f` is `Arrow.homMk (d f) (m f)`. Its commutativity is exactly

```
d f ≫ p (Lf) = 1 = i (Rf) ≫ m f,
```

using `K.left_counit` and `V.left_unit`. Naturality follows by projecting naturality of `K.δ`
and `V.multiplication`. The `Δ_point` and `Δ_copoint` equations then follow by ordinary-component
projection from `comultiplication_fac`, `V.right_unit`, `K.right_counit`, and
`multiplicationSquare_fac`.

The higher equations use the real cofree coalgebras and vertical pasting, not an assumed
compatibility field:

* `comultiplicationCell K f` is the cofree-coalgebra morphism with canonical square
  `comultiplicationSquare K f`; its cell law is `K.coassoc`.
* `distributivityFirstCell V f` pastes the horizontal identity on `cofree f` with the
  comultiplication cell at `Rf`, landing in the precisely indexed intermediate
  `cofree f ⋆ cofree (LRf)`.
* `distributivitySecondCell V f` pastes comultiplication at `f` with `L.map (Δ f)`, landing in
  `composite V (Lf)`.
* `distributivityLeftHom V f` is reconstructed multiplication at `f` followed by
  comultiplication. `distributivityRightHom V f` is the two pasting cells followed by
  reconstructed multiplication at `Lf`.

`cofree_hom_ext` identifies these two maps. On the left counit square, comultiplication collapses
by `K.left_counit`; on the right, `comp_multiplicationHom_counit` applies. The remaining square
identity follows from naturality of `p` at the central square and `K.left_counit (Rf)`. Projecting
the resulting `distributivityLeftHom_eq_right` to right components proves the named equation

```
m f ≫ d f = d (Rf) ≫ Z.map (Δ f) ≫ m (Lf).
```

This is `distributivity_middle`. It supplies the middle component of both higher laws;
`K.coassoc` supplies the other component of `Δ_δ`, and `V.assocMultiplication` supplies the other
component of `Δ_μ`.

Finally `toAlgebraicWFS` stores exactly `F`, `K.δ`, `V.multiplication`, and `V.distributivity` in
the actual `AlgebraicWFS` fields. `toAlgebraicWFS_toComonad` is equality with `K.toComonad`, and
`toAlgebraicWFS_toMonad` is equality with `V.toMonad`, both by `rfl`.

## Consumer and assumptions

`DistributivityConsumer.lean` is a separate ordinary-import consumer. It uses the already accepted
forward adapter to instantiate every major construction and equation on the concrete identity-left
AWFS on `Type.0`, including both pasting cells, the cofree comparison, the middle identity, all
four distributivity laws, AWFS field projections, and both recovery equations. This existing AWFS
is used only downstream as concrete input to the adapter; the construction module neither imports
the consumer nor assumes an AWFS.

`DistributivityAudit.lean` reports axioms for 18 principal constructions/theorems. Every report is
exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Final receipt

Pinned compilation used Lean 4.37.0 (`8ace68f…c1d`) through
`python3 .skill/tauceti-contribute/scripts/tauceti.py --repo ROOT lake env`, with
`-DwarningAsError=true`. The construction was rebuilt after deleting its previous artifacts, then
the consumer and audit were rebuilt in separate ordinary compilations. See
`receipts/final-build.log`.

Final construction: 342 lines; consumer: 124 lines; audit: 25 lines. No forbidden placeholders,
custom axioms, `native_decide`, `set_option`, or `nolint` occur in the construction/consumer.

Final SHA-256 (also in `receipts/source-sha256-before.txt` and
`receipts/source-sha256-after.txt`, compared byte-for-byte):

```
34a0eb3ee951d67f7f8bfcdb0416b919168d25ccbf31e93b5ab8baf650f80d90  AlgebraicCoalgebraProp4Distributivity.lean
bcf94a8c20e549f7af3129ec19ac17d6675e7ccec8c0e0855b8527657400866f  DistributivityConsumer.lean
e76598366972219d8f5ce7077169321c1dc4ba6ec3a208702a1c42fe87090e3d  DistributivityAudit.lean
7e040cd52e737e93241e43ac4b7c4a8cf62b1f88c83daf3d764423dac369b544  accepted AlgebraicCoalgebraProp4.lean (unchanged)
9135a949179425d6ba741bc980c3b4400e793b1b52192fdf523848a53b4545e6  accepted Prop4Consumer.lean (unchanged)
```
