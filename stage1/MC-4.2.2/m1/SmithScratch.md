# Smith proof notes

Direction A: direct Beke construction.

Useful simplifications found locally:
- `SmallObject.SuccStruct` supports non-functorial successors.
- Iterating in `Over Y` removes codomain transport from the modified small-object argument.
- Board d3 finds that density directly proves `W ⊓ J.rlp ≤ I.rlp`; that is Direction B, not adopted here.
- Common missing helper: coproduct closure from pushout + transfinite-composition closure.

Current implementation starts with Beke Lemma 1.9, indexing by `i : I`, `w : solutionSet i`, and arrow morphisms `i ⟶ w`.
