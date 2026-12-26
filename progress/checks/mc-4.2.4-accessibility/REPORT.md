# Direction A: accessibility from small filtered generation

## Result and location

Completed the accessibility/retract prerequisite for Model Categories §4.2.4, independently of
§4.2.3. The work is committed on `pr/left-proper-smith` in

`/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-cat-presentability`

at `0c1a850ff41ba8c8b0c1078482e02ec6405753f4`, on the required base
`6f3faf4e7cc0f0d96a978051a9b35c78368e118a`. The first commit is
`666b8c8c8503a7b5523b94525811cc355aecfb71`. The worktree is clean. No MC §4.2.3 source or
finished `pr/sub-*` ref was changed.

Files:

- `TauCeti/CategoryTheory/ObjectProperty/FilteredGeneration.lean`
- `TauCeti/CategoryTheory/MorphismProperty/FilteredColimits.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/SolutionSetCondition.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/FilteredGenerationConsumer.lean`

## Exact representation

For an object property `P`, `HasSmallFilteredGenerator P` means

```
∃ P₀, EssentiallySmall P₀ ∧ P₀ ≤ P ∧ P ≤ ind P₀.
```

Filtered-colimit closure is `P.IsClosedUnderCardinalFilteredColimits ℵ₀`. This is closure under
all small ordinary filtered colimits; no smallness of `P` itself is assumed. For a morphism
property `W`, these are applied to `W.objectPropertyArrow`. The convenience theorem
`hasSmallFilteredGenerator_objectPropertyArrow_of_isSmall` constructs this witness from an
ordinary small `W₀ : MorphismProperty C` with `W₀ ≤ W` and
`W.objectPropertyArrow ≤ ind W₀.objectPropertyArrow`.

`MorphismProperty/FilteredColimits.lean` proves that arrow-object closure at `ℵ₀` is equivalent
to Mathlib's `W.IsStableUnderFilteredColimits.{w,w}` under `HasFilteredColimitsOfSize`. The
equivalence is `isClosedUnderCardinalFilteredColimits_objectPropertyArrow_aleph0_iff`.
Direction B can retain its standard premise.

## Accessibility proof

The main theorem is `exists_cardinalInd_eq_of_hasSmallFilteredGenerator`. For an accessible
cocomplete `C` and filtered-closed `P` with the above small generator, it gives a regular `κ`,
`IsCardinalAccessibleCategory C κ`, and `Q ≤ isCardinalPresentable C κ` such that
`P = Q.cardinalInd κ`.

1. Let `P₀` be the small generator. Choose one regular cardinal uniformly making all objects of
   `P₀` presentable. Enlarge it, if necessary, to `κ` sharply above `ℵ₀`, also above an
   accessibility cardinal of `C`.
2. Reindex a filtered presentation of `X ∈ P` by a directed poset using
   `IsFiltered.exists_directed`. Consider all bounded ordinary-filtered subsets of that poset.
   `FilteredSubsetPresentation.isColimit` exhibits `X` as the colimit of their subcolimits.
3. Sharply-greater-than-`ℵ₀` makes the index of bounded filtered subsets `κ`-filtered. Each
   subcolimit remains in `P`, by ordinary filtered closure. It is `κ`-presentable: its stages
   come from `P₀`, and its index has fewer than `κ` arrows. Hence the subcolimits belong to
   `Q = P ⊓ isCardinalPresentable C κ`.
4. This proves `P ≤ Q.cardinalInd κ`. The reverse inclusion follows from `Q ≤ P` and filtered
   closure of `P`. Thus `P = Q.cardinalInd κ`.

Now `ObjectProperty.isCardinalAccessibleCategory_cardinalInd` proves accessibility of the full
subcategory, yielding `isAccessibleCategory_of_hasSmallFilteredGenerator`. The inclusion is
already accessible at `ℵ₀`, yielding
`isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0`. Consequently
`solutionSetConditionAt_of_hasSmallFilteredGenerator` applies the existing
`solutionSetConditionAt_of_isAccessible` with no additional presentability or smallness premise
on `W`. The direct standard-premise wrapper is
`solutionSetConditionAt_of_isStableUnderFilteredColimits`; the ordinary-small-set wrapper is
`solutionSetConditionAt_of_isSmall_filteredGeneration`.

## Retract proof

`isStableUnderRetracts_of_isClosedUnderFilteredColimits` needs only filtered-colimit closure of
the arrow object property. A retract `f` of `g` gives a split epimorphism `r : g ⟶ f` in
`Arrow C`. The existing `Quiver.Hom.isColimitOfSequenceOfIsSplitEpi` presents `f` as the
sequential colimit of the chain on `g` whose transition is `r ≫ section_ r`. After lifting `ℕ`
to the required universe, every stage is in `W`, so the colimit arrow is in `W`. The standard
premise is handled by `isStableUnderRetracts_of_isStableUnderFilteredColimits`.

For the colimit-stability equivalence, a natural transformation `f : X₁ ⟶ X₂` determines an
arrow diagram. Compatible colimit cocones determine an arrow cocone. `Comma.fstSndJointlyReflectColimit`
proves it is a colimit from the two underlying colimit proofs. This supplies both directions of
the equivalence.

## Verification actually run

- Named build with `--wfail` for all four modules and `Smith.lean`: passed.
- `lake env lean -DwarningAsError=true` on each of the four absolute source paths: passed.
- Ordinary-import consumer: passed. All nine principal `#print axioms` reports list only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Exact-base `lake lint -- --base 6f3faf4e7cc0f0d96a978051a9b35c78368e118a`: passed;
  4 changed modules, 35 declarations, no candidate violations.
- Native `LocalAxioms` on the explicit four-module list: 36 compiled declarations,
  0 violations.
- `git diff --check`, forbidden-construct scan, line-length scan, and clean-status check: passed.
  Files have 129, 106, 207, and 93 lines; no line exceeds 100 characters. Diff is +429/-13.

A full unscoped `lake test` was attempted before the conversion was added. It stopped on an
unrelated `progress/accepted` inventory file and a missing `HomotopyExtensionConsumer.olean`.
It did not replace the explicit native checker described above, and was not rerun. No external
CI, PR, submission, or MC §4.2.3 claim is made. The model-category assembly and left-properness
proof belong to Direction B/coordinator integration.

Source hashes at the final commit:

- `3b7a5cfde3f66e9af17e8f34461b2178b4035f44621624f31041f08b76a24375`
  `ObjectProperty/FilteredGeneration.lean`
- `a7ce93981dc1655a2176704efe8e33f92457f7646fccbece5b0912463c69717b`
  `MorphismProperty/FilteredColimits.lean`
- `ee11a5a912cd31810acc40834efe4b9b6be6ea30d465c88c63a0e55e4cf6570e`
  `SolutionSetCondition.lean`
- `ad904d97398ce21b707ee7da0428a5fbadb66ccc8292067253bc015ca06f68d3`
  `FilteredGenerationConsumer.lean`
