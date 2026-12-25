# Generic idempotence obstruction and verified partial construction

Green head: `b7df2ce0023e3678de90c9a6562237d8448cad82` (allocated base `1b0af99301ec2232b619b69d4d47b75d8e37aa70`).

## Verified sources

- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition/Concatenation.lean`: raw lexicographic index and diagram, same-block/cross-block computation, bottom inclusion, raw cocone, and a full raw colimit proof.
- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition/Pruning.lean`: `PruningData`, recursive cocone extension through covered isomorphism successors, naturality, and colimit preservation.

The named build `lake build --wfail TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition.Concatenation TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition.Pruning` passed at the green head. The worktree is clean.

## Precise counterexample to unrestricted idempotence

Take `P = ofHoms (fun _ : PUnit => p)` on `Type 0`, where `p : ℕ → ℤ` is
`p 0 = 0`, `p 1 = p 2 = 1`, and `p (n+3) = 2`. Choose an equivalence
`e : ℤ ≃ ℕ` with `e 0 = 1` and `e 1 = 2`. The maps
`f = p : ℕ → ℤ` and `g = e ≫ p : ℤ → ℤ` each have a one-cell presentation,
so both lie in `transfiniteCompositions P`. Their composite `q = p ≫ e ≫ p`
lies in the iterated class.

The nonempty fibers of `p` have cardinalities 1, 2, and countably infinite.
But `q⁻¹(1) = {0,1,2}` has cardinality 3. Also `q` is not an isomorphism
(it is not injective). Every nonidentity `P`-cell presentation is therefore a
one-cell arrow-isomorphic copy of `p`: a chain of two actual `p` steps is
impossible because the target `ℤ` of the first step is not the source `ℕ` of
the next. Length-zero presentations give isomorphisms. Hence
`q ∉ transfiniteCompositions P`, although `q` is a transfinite composition of
two members of that class. Unrestricted idempotence would imply multiplicativity
and is false. `P.RespectsIso` is a necessary iso-invariance repair, not the
forbidden `P.IsStableUnderTransfiniteComposition` premise; `pushouts I` already
has `RespectsIso`.

## Incomplete work

The requested flattening and selected-cell consequence were not proved. An
outer-limit cutoff implementation was reverted after dependent naturality
failures in the raw-cutoff diagram isomorphism. No conditional helper is being
reported as the requested theorem, and no nested-class-only result is claimed.
