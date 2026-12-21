# WeakFactorizationSystems §1.1.3 preflight — 2026-12-21T17:41:37Z

## Target and current upstream

Canonical `ModelCategoryTheory/WeakFactorizationSystems/README.md:93–98` requires induced weak
factorization systems on `Cᵒᵖ`, `Over X`, `Under X`, and a product of categories, plus uniqueness of
the WFS realized by a functorial factorization and identification of its classes with retracts of the
factorization maps. The run requires a binary product of two WFS inputs with componentwise classes,
not merely `C × C`, and both class equalities for uniqueness.

Freshly fetched upstream is `08f33bc6416fc0dd0d21d5d737bf199d45341239`. The pin remains Lean
`4.38.0-rc2`, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current upstream
`TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean` supplies only the generic
`isWeakFactorizationSystem_llp_rlp`, not these constructions. Pinned Mathlib supplies
`IsWeakFactorizationSystem`, `IsWeakFactorizationSystem.mk'`, `MapFactorizationData.op`,
`FunctorialFactorizationData`, `MorphismProperty.op/over/under/prod`, and the retract argument.
The historical local `programme` `Factorization.lean` is not on upstream and is forbidden as a
stacked dependency.

## Live claims and duplicate evidence

Fresh GitHub API searches were made before allocation. Open PR #63040 was inspected by details and
changed files: it adds only `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean` for
ModelCategories §2.1.1–2.1.2, not the generic WFS constructions. Open PR #59149 is spectra-specific
and likewise does not supply this target. The only open WeakFactorizationSystems Intention is the
programme's own #7256; its scope does not include §1.1.3, so this is ownership confirmation rather
than a collision. No new Intention, PR, issue or comment is created by the run.

## Run and resources

Ultramath run `smxxk6py4` uses two `moonshotai/kimi-k3.1-pro` members, 400 steps each and a 720-minute
limit. Direction A is direct element-wise factorization/lifting/retract construction; Direction B is
generic property-level transport and retract closure. Both must submit the complete target.

- A: `pr/wfs-op-slices-products`, `../verify-wfs-op-slices-products`, exact base above.
- B: `al/wfs-op-slices-products`, `../verify-wfs-op-slices-products-alt`, exact base above.

Both package directories symlink to the matching rc2 packages. Small direct elaborations may use the
completed universal-property A build read-only as a dependency overlay. No new full cache, full named
build or whole-library test is permitted in this run; a selected exact candidate will receive those
checks separately. Disk at allocation is 55 GiB free. The 15/10 GiB start/floor and below-25 cleanup
rules remain in force, with all source, branches, receipts and target `.olean` parts protected.
