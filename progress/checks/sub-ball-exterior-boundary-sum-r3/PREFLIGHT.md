# Boundary-sum r3 preflight — TauCeti#70406 second-review repair

## Exact start

* Worktree: `verify-ball-exterior-boundary-sum`.
* Branch: `pr/sub-ball-exterior-boundary-sum-r3`.
* PR head: `91729a749cc2ee9c60825982d6101c82ba2d71e7`.
* Current upstream main: `47b8dff129a73cc13dc623c8148b27374112d02d`.
* Clean merged start: `cd078cc4917472ac9a19bc095b808d31c0e9b993`.
* Target files: `BicollarSide.lean`, `BallExterior/BoundarySum.lean`, and, only for the
  `boundaryProj_collarDiffeomorph` simp lemma, `Collar/Basic.lean`.
* **Do not edit `BallExterior.lean`.** TauCeti#70405 owns that file and its content is not part of
  this repair.

## Required repair, from the eighth note

1. Define one off-collar chart `(inclusion).symm ≫ₕ (subtypeVal ≫ₕ e)` on an open `C \ range f`,
   for an open partial homeomorphism `e` from `M` to `EuclideanHalfSpace (n + 1)`. Prove the
   source/target lemmas, four transition statements, and the atlas assembly with `IsManifold`,
   smooth inclusion, boundary and interior. Specialize to `sideChartedSpace` and the ball exterior.
   Delete the named parallel `BoundarySum` lemmas and copied bodies listed in the note. Do not
   change the names/statements of public results already on main in `BicollarSide.lean`.
2. Derive `hφi : range φ ⊆ interior X` from `hφd` when `k ≠ 0` using
   `IsLocalDiffeomorph.preimage_interior`. Replace `hφi` by `hk0 : k ≠ 0` in the five public
   diffeomorphism statements; private lemmas not mentioning `k` may keep `hφi`.
3. Make `diffeomorph_apply_of_mem_radial` take `u` and `hu : q = φ (r • u)` and conclude `.inr u`.
   The other application lemma takes `hx : q ∈ boundary X` and concludes `.inl ⟨_, hx⟩`. No
   `Exists.choose` or existential.
4. Add `interior_ballExteriorChartedSpace` in the form
   `Subtype.val ⁻¹' (range (fun u ↦ φ (r • u)) ∪ boundary X)ᶜ`.
5. Make `boundaryProj_collarDiffeomorph` a public simp lemma of `EuclideanHalfSpace` in
   `Collar/Basic.lean`; make `coe_collarPiece` and `collarChart_apply_collarPiece` simp lemmas.
6. Use `Topology.IsOpenEmbedding`, not `TauCeti.BallExteriorBoundarySum`, for the public
   `ballExteriorChartedSpaceOfHalfSpace`, `isManifold_…`, `boundary_…`, `interior_…`,
   `contMDiff_subtypeVal_…`, and `boundaryBallExteriorDiffeomorphSum` declarations. Use `notMem`,
   and `range`/`boundary` rather than `radial`/`ambient` in names, including
   `disjoint_boundary_range`.
7. Remove the four unused imports `Normed.Module.Ball`, `Ball.Radial.Equiv`, `Instances.Cylinder`,
   and `LocalDiffeomorph.Constructions`.
8. Make `collarChart_symm_mem_collarChart_source` state its result in its docstring. Replace the
   long `simp only` chain in `ambientChart_spec` by a lemma `mem_…_source_iff`. Preserve comments
   on any remaining `replace … := …` steps.
9. Rewrite the Q1–Q5 quality pass for the new statements.

## Permanent boundary

TauCetiRoadmap #285 remains excluded as a general work area. This run is limited to the explicitly
assigned existing-PR repair above. Do not add any new collar, gluing, handle, tubular-neighbourhood
or connected-sum result, and do not use that exclusion to expand the repair beyond these findings.
Existing collar and gluing results already in Tau Ceti may be consumed.

## Gate and resources

Require an exact committed clean head, changed-module `--wfail` build, every changed-source
warning-fatal replay, exact-base scoped lint, native LocalAxioms, ordinary-import consumers and
principal standard-only axiom reports, actual long lines and declaration spans at most 50, and a
Q1–Q5 pass with theorem-by-theorem Q3. No `sorry`, new axiom, `native_decide`, `set_option`, library
Consumer/Checks/Examples file or anonymous example. Additions <3000 and new files <1250 lines.

Use the pinned wrapper with absolute paths and TMPDIR=repo/.scratch, one build at a time in the
worktree, >=15 GiB before builds/replays and never below 10. Do not delete any source, ref, package,
build output, worktree or scratch directory. Coordinator builds are paused while the member works.
No full verifier, external CI, push, PR, issue, comment, cell-complex work, Reedy work, MC4.2.3 or
MC4.3.2 follow-up in this run. The submission gate is the three checks above, not a full receipt.
Record the exact head/files/checks/gaps and do not claim success with an unrun gate.
