# Strict recognition: `precompositeIso` and `compositeAlgebra`

## Closed result

The actual strict-double-category `Presentation` now has the required declaration

```lean
def precompositeIso (a b : P.adj.toMonad.Algebra) (hab : a.A.right = b.A.left) :
    CIso H ((totalArrowFunctor (D := D) H V U).obj
      (@precomposite C H V D U F P a b hab))
      (@compositeArrow C H V D U F P a b hab)
```

No field or hypothesis of `Presentation` was changed. `precomposite`, its original vertical
pasting, `precompose`, `compositeArrow`, and both endpoint lemmas are unchanged. The explicit
`totalArrowFunctor` is retained; the new target file does not use `StrictDoubleFunctor.vFunctor`.

`compositeAlgebra` is also defined for the same variables with exact carrier `compositeArrow`,
by applying the accepted `Algebra.ofCarrierIso` to the comparison algebra of `precomposite` and
`precompositeIso`. Its carrier equality is `rfl`.

## Argument

Write `ea` and `eb` for the ordinary-arrow isos induced by the two strict-inverse carrier
equalities. The proof derives two component-pasting equations directly from `Arrow.w ea.hom`
and `Arrow.w eb.hom`:

```text
ha : cast haL ≫ a.A.hom = U.vMap va.hom ≫ cast haR
hb : cast hbL ≫ b.A.hom = U.vMap vb.hom ≫ cast hbR
```

For the midpoint, `precompose` and proof irrelevance give

```text
congrArg U.obj precompose = haR.trans (hab.trans hbL.symm).
```

Consequently `eqToHom_trans` proves the structured midpoint pasting equation
`cast haR ≫ cast hab = cast (congrArg U.obj precompose) ≫ cast hbL`, with no elimination of
`hca`, `hcb`, or any type mentioning an inverse object. The separate generic lemma `vMap_cast`
maps a vertical equality transport using only `U.vMap_id`.

After `U.vMap_comp`, `Arrow.isoMk`'s square is closed by explicit three-map `Category.assoc`
rewrites exposing `ha`, the midpoint equation, and `hb` in that order. There is no `cat_disch`,
whole-carrier transport, dependent carrier elimination, or `eqToHom` simp loop.

## Checked replay

Run `./verify-final.sh` in this directory. The last replay rebuilt Cells, Factorization,
Composition in dependency order, then the plain root `StrictRecognitionConsumer` with the pinned
Tau Ceti wrapper and `-DwarningAsError=true`. It printed:

```text
PASS AlgebraicStrictRecognitionCells
PASS AlgebraicStrictRecognitionFactorization
PASS AlgebraicStrictRecognitionComposition
PASS line caps, no forbidden constructs, 13 allowed axiom reports
```

The ordinary-import consumer checks both new exact interfaces. Its `precompositeIso` and
`compositeAlgebra` axiom reports are each exactly
`[propext, Classical.choice, Quot.sound]`. Before/after source manifests are identical; target
`.olean` and `.olean.server` artifacts are present. Final SHA256 values:

```text
7712ed61281ed2603bdb94777f1090cf7679f67b59bb429813f270b17ddf3c04  Cells.lean
bea4056fdfafd764772bec462d6e6bbb372e6943d8552ea46238c99a82acc324  Factorization.lean
8808306a59b4fc2005b6bac006e03eed8d9e205254240334704e4f9c450b53b7  Composition.lean
f0a91ad5d141e23e5e4c4a904e8e7f0a381fb043a76df254e9eca118b2c7a29a  StrictRecognitionConsumer.lean
```

Raw early failures, including the supplied failed square and the new component-development
failures, are retained in `logs/`. This is the focused carrier-iso/algebra result only: normalized
Prop4 composition transport, AWFS formation, and the original strict-double-category comparison
remain outside this submission and were not attempted.
