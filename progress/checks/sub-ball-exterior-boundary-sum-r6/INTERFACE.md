# Round-6 interface plan (fixed before Lean edits)

Base `66a97bea044698a243b69e14ccddb6eb0f52fe4e`; starting merged HEAD
`304a0c5673d5a0221fb2a39bc804dc1fb1bb8881`. Only branch
`pr/sub-ball-exterior-boundary-sum-r6` in the named worktree is edited.

## 1. Collar source/target API

Canonical home: `TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean`, namespace
`TauCeti.IsBicollar`, immediately after `collarChart_symm_apply`, beside the existing collar API.
Both declarations are public because `collarChart` and `collarPiece` are public and their bodies are
not part of the intended consumer interface.

Exact statements (with the file's existing variables):

```lean
@[simp]
theorem collarPiece_mem_collarChart_source_iff (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) (q : N × EuclideanHalfSpace 1) :
    collarPiece hC q ∈ (collarChart (n := n) hC hb y).source ↔
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source
```

```lean
theorem mem_collarChart_target_iff (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) {z : EuclideanHalfSpace (n + 1)} :
    z ∈ (collarChart (n := n) hC hb y).target ↔
      ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
        (chartAt (EuclideanSpace ℝ (Fin n)) y).target
```

Only the source rule is `@[simp]`, as requested. The target rule is intentionally not an additional
simp rule. Neither declaration needs a compactness, manifold-regularity, nonempty, or boundary
hypothesis beyond the existing charted-space/topological variables and `hb`, `hC`.

Delete, with no alias or compatibility wrapper:

- `collarDiffeomorph_symm_fst_mem_chartAt_target_of_mem_collarChart_target`;
- `exists_of_mem_collarChart_source` (the new iff and the public inverse equation cover every use).

Caller migration:

1. Three forward uses of the old target lemma become `(mem_collarChart_target_iff ...).mp`.
2. `collarChart_symm_mem_collarChart_source` rewrites its hypothesis with
   `collarChart_symm_apply` and `collarPiece_mem_collarChart_source_iff`.
3. `exists_collarPiece_eq_offRangeChart_symm` uses the explicit pair displayed by
   `collarChart_symm_apply`; the new source iff discharges its first-coordinate source proof.
4. `chartAt_homeomorph_of_mem_range` in `BoundarySum.lean` obtains its collar-piece representative
   from `collarChart_symm_apply` and `OpenPartialHomeomorph.left_inv`, rather than recreating an
   existential compatibility lemma.
5. Re-run a full-tree search for both deleted names and for sibling one-way collar source/target
   statements after the edits.

## 2. General local-diffeomorphism image theorem

Canonical home: `TauCeti/Geometry/Manifold/Boundary/Basic.lean`, after the chart-independence
results, in root namespace `IsLocalDiffeomorph` so dot notation works. It is public and documented
in the module overview. This is a general manifold-boundary file and already publicly imports the
Mathlib module containing `preimage_interior`; no new import is needed.

Exact signature, at the same generality as Mathlib's `IsLocalDiffeomorph.preimage_interior`:

```lean
theorem IsLocalDiffeomorph.range_subset_interior
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {k : WithTop ℕ∞} {f : M → N}
    (hf : IsLocalDiffeomorph I J k f) (hk : k ≠ 0) :
    Set.range f ⊆ J.interior N
```

The proof reuses `hf.preimage_interior hk` and `ModelWithCorners.interior_eq_univ`. There is no
`IsManifold`, compactness, finite-dimension, Hausdorff, or target-boundaryless assumption. The
`BoundarylessManifold I M` source instance and `hk` are exactly the additional hypotheses needed to
turn the source interior into `univ`. Documentation says **image of `f`**, not range of `f`.

Delete the private `Topology.IsOpenEmbedding.range_subset_interior` and its local `omit` from
`BoundarySum.lean`. Replace all five uses with `hφd.range_subset_interior hk0`. Do not leave a
ball-exterior wrapper.

## 3. Documentation repairs

In `BicollarSide.lean`:

- `coe_collarPiece`: retain the post-merge formula
  `(collarPiece hC p : M) = b (p.1, p.2.val 0)`, which already agrees with the definition and
  `collarChart_symm_apply`; replace the misleading prose with: “In the ambient space, the collar
  piece at `p` is the bicollar `b` at the point `p.1` of `N` and the normal coordinate
  `p.2.val 0`.”
- `sideChartedSpaceOfCharts_chartAt`: say a collar chart on the image of `f`.
- `boundary_sideChartedSpaceOfCharts`: state that the boundary is the part of `range f ∪ D` in `C`,
  where `D` is the zero-normal set for `e x` at `x`.
- `interior_sideChartedSpaceOfCharts`: state the complementary statement using the same name `D`.
  Search all changed files for the false phrase “collar image” and for prose range/image drift.

In `BallExterior/BoundarySum.lean`:

- The module bullet for `isManifold_ballExteriorChartedSpaceOfHalfSpace` and
  `contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace` explicitly assumes that `X` is a
  `C^k` manifold with boundary, `k ≤ ∞`, and the open embedding `φ` is a `C^k` local
  diffeomorphism.
- The inclusion theorem's docstring states those same hypotheses.
- Keep the distinct topological atlas and boundary statements unchanged: they really do apply to
  every open embedding and positive radius.

The `BallExterior.lean` overview's smoothness bullets are checked as siblings and will state `C^k`
and the `k ≤ ∞` restriction where needed, without changing declarations or importing #70405 work.

## 4. External ordinary-import consumers

All consumers live outside the library in `$S` and use ordinary `import`, never library test files.

- `CollarConsumers.lean`: import `TauCeti.Geometry.Manifold.Boundary.BicollarSide`; check both
  directions of both iffs, bare `simp` for the source rule, `coe_collarPiece`,
  `collarChart_apply_collarPiece`, and `collarChart_symm_apply`. Use an arbitrary nonzero normal
  coordinate hypothesis where a nonidentity example is meaningful.
- `RangeInteriorConsumers.lean`: import `TauCeti.Geometry.Manifold.Boundary.Basic`; check dot
  notation and the fully general signature, then instantiate a nonidentity smooth local
  diffeomorphism of a boundaryless model if the pinned API provides a concise construction.
- If the concrete construction is not robust, retain a generic nonidentity consumer rather than
  adding assumptions to the library theorem; the generic collar equations still exercise
  nonidentity coordinate maps through `collarDiffeomorph`.

Every external file is replayed with `-DwarningAsError=true` and included in the 100-character and
50-line audits. No external consumer is committed.

## 5. Boundaries and verification scope

No #70405 declaration or repair content, no collar-neighbourhood/gluing theorem, no GT/AL/well-order
work, no GT3.2.14, §3.3, or TauCetiRoadmap#285, no pins/scripts/lakefile/.github edits, no push or
publication. After edits recompute changed modules and actual direct importers. Build only those
with `--wfail`, then run exact-base scoped lint, native LocalAxioms, focused module-system and axiom
checks, all source/consumer replay, review.py on each committed candidate, and whole-file rubric
passes with declaration-specific Q1–Q5 from the exact-base diff.
