# Review dispositions — TauCeti#70405 round 5

Final candidate: `94ef67eda34c23721c97b46e1e01e23f9c8a1119`

## Primary review findings

### `discussion_r5091910690` — reuse: repaired

- Added `TauCeti.ballDiffeomorph` next to `doubleBallDiffeomorph`, defined exactly by
  `(unitBallDiffeomorph E).symm.trans` and the subtype restriction of
  `Diffeomorph.smulAdd ∞ r 0 hr.ne'`.
- Added `coe_ballDiffeomorph_apply`, whose value is
  `OpenPartialHomeomorph.univBall 0 r x`; `doubleBallDiffeomorph` is derived by pre-scaling this
  construction while retaining all characteristic equations.
- Deleted `univBallToOpenBall`, `coe_univBallToOpenBall`, its surjectivity/embedding/open-embedding
  plumbing, `isLocalDiffeomorph_univBallToOpenBall`, and
  `Geometry/Manifold/LocalDiffeomorph/Ball.lean`. Consumers use the bundled `.surjective`,
  `.toHomeomorph.isOpenEmbedding`, and `.isLocalDiffeomorph` fields instead of new aliases.
- Deleted `norm_univBallToOpenBall_common`; the norm criteria use the named facts directly.
- Restated norm and sphere results as `OpenPartialHomeomorph.norm_univBall`,
  `norm_univBall_lt_one_iff`, `norm_univBall_eq_one_iff`, and `univBall_image_sphere`, with only
  normed-group/normed-space hypotheses. The analysis module imports no manifold module or
  `Ball.Opens`.
- Removed the obsolete local-diffeomorphism and `Ball.Opens` imports and rebuilt every actual
  direct importer.

Evidence: `reuse-initial.log`, `reuse-final.log`, `target.diff`, `final-checks.log`, and
`focused-build-final.log`.

### `discussion_r5091910700` — public API: repaired

- Added `mem_imageUnitSphere_iff`, `mem_imageClosedUnitBall_iff`, and
  `mem_boundedBallExterior_iff` beside `mem_imageOpenUnitBall_iff`, using embedding injectivity.
- Added public `unitBallParameter_def := (rfl)` and made `unitBallParameter_sq_mul` public.
- Made all four membership lemmas simp rules and tested them with ordinary imports and bare `simp`.
- The four image/exterior objects are now unexposed `def`s with named `_def` equations, so simp
  reaches those membership rules instead of unfolding their bodies first.
- Added the general side inverse/coercion and forward-radial computation rules and the bounded
  exterior boundary diffeomorphism with both corresponding rules.

Evidence: `RadiusBallConsumer.lean`, `BoundedConsumer.lean`, `SideBoundaryConsumer.lean`, and
`final-checks.log`.

### `discussion_r5091910709` — generality: repaired

- Added `TauCeti.IsBicollar.sideBoundaryDiffeomorph` to `Boundary/BicollarSide.lean`, with forward
  map `(Function.invFunOn b univ x).1` and inverse the radial inclusion at time zero. It assumes
  only the charted side data, `Nonempty N` required by `invFunOn`, manifold compatibility and the
  radial local-diffeomorphism hypothesis actually used.
- Derived `ballExteriorBoundaryDiffeomorph` from that general construction and deleted
  `exists_invFunOn_sphereBicollar_boundary` and
  `contMDiff_invFunOn_sphereBicollar_boundary`.
- Added `boundedBallExteriorBoundaryDiffeomorph` in the canonical successor-indexed radial section,
  also by direct specialization, with no copied proof or transport chain.
- Moved `imageClosedUnitBall_eq_range` and `isCompact_imageClosedUnitBall` to the general `Images`
  section for arbitrary `n`, retaining `1 < R`.
- Q3 review dropped `1 < R` from `nonempty_boundedBallExterior_ofOpens_ballOpens` and weakened
  `contMDiff_boundedRadialBicollar` to `0 < R`; both weaker signatures have external consumers.

Evidence: `INTERFACE.md`, `declarations.tsv`, `signature-report.log`, `QUALITY.md`, and
`BoundedConsumer.lean`.

### `discussion_r5091910722` — documentation: repaired

- `apply_ballExteriorBoundaryDiffeomorph` now says that the radial embedding of the forward image
  of a boundary point is that point.
- `boundedBallExteriorChartedSpace` is documented as the half-space charted structure on the
  complement of the embedded open unit ball, with bounded-radial collar charts on the embedded
  unit sphere and ambient manifold charts elsewhere.
- The bounded module docstring explains deletion of a ball for connected sums, contrasts its
  bounded source with `ballExterior` for open embeddings of all Euclidean space, and lists the
  charted-space, manifold, boundary, interior, subtype-inclusion and boundary-diffeomorphism APIs.
- New documentation says `C^k` instead of “smooth” where appropriate, and contains no roadmap or
  coordination/status language. Unrelated pre-existing docstrings were not rewritten.

Evidence: whole-file documentation review and `criterion-audit.log`.

## Analogous and whole-branch defects repaired

- Removed the repeated radial setup and unused imports instead of fixing only the cited lines.
- Replaced the old existential inverse helper with `invFunOn_sideBoundary`, which takes the radial
  witness and equality as arguments; no `Classical.choose` statement was carried into the general
  API.
- Documented or eliminated flagged definitional steps and removed a 163-character line and a
  103-character line. Final counts are zero lines over 100 and zero declaration spans over 50.
- Rechecked every direct importer after import edits: 74 targets, 23,662 jobs, all warning-free.
- Regenerated declaration-specific Q1–Q5 for 68 declarations after the final edits, including all
  private helpers and proof-only changes; maximum span 38.
- Replayed 57 public signatures and 57 native axiom reports, all with exactly
  `[propext, Classical.choice, Quot.sound]`.
- The stock `axioms` executable was attempted with `AXIOMS_ONLY_MODULES`, but requires a root
  `TauCeti.olean` absent from the focused build. No full-library build was triggered; the successful
  native changed-module report is `local-axioms.log`.

## Final status

All four primary findings and the analogous occurrences are repaired. The final full criterion pass
found no unresolved defect. Exact-base scoped lint, scoped module-system, the 74-target build,
external consumers, signature and axiom reports, declaration-span checks and `git diff --check` all
pass. The worktree is clean and TauCeti-only; nothing was pushed or published.
