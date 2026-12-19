# Full original coalgebra strict-double recognition

## Result

The original strictly comonadic presentation is recognized, without auxiliary vertical or
comparison premises. For every concrete `P : ComonadicPresentation (D := D) H V U F`,
`CoalgebraConcreteRecognition.lean` exports

```lean
P.topStrictDoubleIso H V U :
  StrictDoubleIso D (CoalgebraArrow.doubleCategory (P.topSourceAWFS H V U))
```

together with

```lean
(P.topStrictDoubleIso H V U).hom.comp
  (CoalgebraArrow.forgetful (P.topSourceAWFS H V U)) = U
(P.topStrictDoubleIso H V U).hom.obj a = a
(P.topStrictDoubleIso H V U).inv.obj a = a
```

Both strict inverse functor equalities are fields of this `StrictDoubleIso`; the ordinary consumer
exercises both explicitly. All original object/horizontal equations, structured cells, horizontal
and vertical identity cells, both pastings, and their boundary transports are retained. The target
is the actual `CoalgebraArrow.doubleCategory`, including its `PLift` cells. No opposite category or
`StrictDoubleFunctor.vFunctor` replacement is used.

## Raw comparisons and AWFS recovery

Direction 1's `ComonadicComparison.lean` proves the original raw identity and binary equations by
full coalgebra transport, the genuine original composite isomorphism, strict co-EM inverse object
laws, and boundary-cast strictness of complete coalgebras. They are consumed directly as

```lean
P.comparisonVertical_top_id_raw H V U X
P.comparisonVertical_top_comp_raw H V U f g
```

The final theorem has no `hid`, `hcomp`, vertical-composition, AWFS, recognition, lifting,
accessibility, cardinal, or presentability argument.

The genuine full `topSourceVerticalComposition` is constructed before AWFS reconstruction. Its
counit/coassociativity structures, both units, associativity, vertical pasting, source cells, and
identity-map cells are all present. `topSourceAWFS` is exactly its generic reconstructed AWFS.
The final consumer also checks:

```lean
(P.topSourceAWFS H V U).toComonad = (P.topSourceComonad H V U).toComonad
(P.topSourceAWFS H V U).toMonad = (P.topSourceVerticalComposition H V U).toMonad
```

and `topSourceAWFS_inducedVerticalComposition_eq_input`. The original adjunction comonad is
recovered up to the genuine `originalComonadIsoTopSourceAWFS`, proved using raw map, counit, and
comultiplication equations, not inferred merely from source normalization.

## Strict comparison proof

1. `ComonadTransport.lean` transports complete coalgebras and coalgebra morphisms along comonad
   isomorphisms, preserving full counit/coassociativity and both strict round trips.
2. `CoalgebraForwardComparison.lean` forms the exact-arrow comparison and transports every original
   source cell. The accepted generic round trip upgrades the two raw equations to reconstructed
   AWFS identity/composition equations.
3. `CoalgebraInverseComparison.lean` uses the real strict co-EM inverse and full coalgebra transport
   to prove exact carrier recovery, both vertical round trips, and forward injectivity.
4. `CoalgebraVerticalReindex.lean` reindexes total arrows and squares along endpoint equalities while
   retaining heterogeneous equality with the original objects.
5. `CoalgebraStrictIsoComparison.lean` constructs both strict double functors. Strict co-EM
   faithfulness gives original cell uniqueness; reconstructed cells round-trip through the forward
   and inverse maps. Both full strict inverse equalities then follow by heterogeneous extensionality.

`CoalgebraRawRecognitionInterface.lean` retains the general raw-input adapter, but the final
`topStrictDoubleIso` closes it using the concrete vertical composition and both proved raw
comparisons. It is not a hidden premise of the final result.

## Verification

Run `./verify-final.sh`. The clean final replay passed:

* the actual merged **50-source, 11,993-line** import closure, dependency-first from sources;
* the pinned Tau Ceti wrapper through `lake env`, warning-fatal `lean -DwarningAsError=true`, and an
  aligned overlay containing every required `.olean` and `.olean.server`;
* matching fresh before/after source hashes (`logs/final/source-before.sha256` and `source-after`);
* the 100-column and 1,250-line checks on every swarm source, with no Probes or forbidden
  sorry/admit/custom axioms/native_decide/set_option/nolint;
* an ordinary-import final consumer exercising exact raw comparisons, both strict inverse laws,
  concrete forgetful/object recovery, and AWFS/comonad/monad/vertical-composition round trips;
* **17 axiom reports**, each exactly `propext`, `Classical.choice`, and `Quot.sound`.

Console log: `logs/final-replay.stdout`. Per-module logs and hash manifests are in `logs/final/`.
The plain accepted Proposition 4 source is compiled once under its plain root module. The canonical
adapter `src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraProp4.lean` re-exports those
same declarations, preventing duplicate definitions across the support and round-trip branches.

The closure exceeds 3,000 lines. No PR-sized package, stacked PR, CI, canonical-source change, or
upstream receipt is claimed. No old member source or canonical Tau Ceti file was edited.
