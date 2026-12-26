# Homotopy-colimits and ball-exterior review-fix launch

Upstream base: `c7483bbfab1e53caab482e0efec3939a7ed90ee5`, already merged into each head.
Read AGENTS.md, progress/RULES.md and full findings at
`.scratch/review-fixes-fifth-20261226/70397-FINDINGS.md` and `70406-FINDINGS.md`.
Original branches and all other refs are immutable. No MC §4.2.3 restart, push, PR, issue,
comment, other ref change, sorry, new axiom, native_decide, set_option or system Lean.
Use the pinned wrapper with absolute worktree and consumer paths. Disk: at least 15 GiB before
builds, never below 10. Only TauCeti files, new files under 1250 lines, lines <=100, spans <=50.
No library Consumer/Checks/Examples or anonymous examples. Require exact-head changed-module
--wfail build, every changed-source replay, exact-base lint, native LocalAxioms and external
ordinary consumers. Redo Q1-Q5. Collars and gluing remain off limits.

## m1 — TauCeti#70397

Worktree `verify-homotopy-colimit`, NEW `pr/sub-homotopy-colimits-r1`, merge head
`50d4e6ca0b5f9407fc6ee1f634e2d5d5794cbf64`; original `60f84620bd` immutable.

Apply all findings: replace duplicated mapped-isomorphism cancellation with
`Iso.inv_hom_id_app_map_assoc`; remove the unused derived-functor `_hLcolim` premise; use
`{J : Type uJ} [Category.{vJ} J]` in both modules; remove the three unnecessary `@[expose]`
annotations and use rfl equation lemmas. Supply the complete limit-side characteristic API,
preferably by a single public opposite-category correspondence rather than copied proofs.
Add only simp annotations whose left side is simp-normal form and accepted by the linter;
QUALITY must list any requested lemmas left out and why. Move `colimConstAdj_unit_comp_const_map_desc`
to a `CategoryTheory/Limits/HasLimits.lean` extension, and both localization Hom equivalences
to `Localization/HomEquiv.lean`. Rename the four composition-order compatibility lemmas as
`homotopyColimitCoconeι_comp_map_compare`, `..._comparisonIso_hom`, `..._inv`, and
`eq_compare_of_homotopyColimitCoconeι_comp`. Remove roadmap labels/proof narration and cite
Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.3.20 and §2.3.14.
Preserve the actual criterion: adjunction plus unit compatibility.

## m2 — TauCeti#70406

Worktree `verify-ball-exterior-boundary-sum`, NEW `pr/sub-ball-exterior-boundary-sum-r1`,
merge head `667023c54a1775cf7df302fd33be96c7ddcd4c21`; original `d79b732660` immutable.

Apply all findings, with the fifth-note override: do NOT move `Boundary/BallExterior.lean`,
because #70405 edits it. Move only the new file to `Boundary/BallExterior/BoundarySum.lean`
and update all imports. Add the public theorem that the exterior subtype inclusion is smooth.
Keep the nonempty-boundary hypothesis only in `nonempty_boundary`; remove it from
`diffeomorph` and dependent APIs, and construct the nonempty witness directly using
`mem_boundary_ambientPoint` with only `hφ`, `hr`, `hφi`, and `hX`. Delete `nonempty_unitSphere`
and use `NormedSpace.sphere_nonempty` where needed. Replace the private chart helper with
`contMDiffAt_symm_of_mem_maximalAtlas`; credit the existing `Boundary/BallExterior.lean` and
`isLocalDiffeomorph_sphereBicollar` construction. Remove unused SmoothMap/ExpDeriv imports.
Replace undocumented change/unrestricted simp/unfolding-heavy and duplicated rewrite arguments
by named projection/chart lemmas or factored calculations. Mark the retained nonempty-boundary
hypothesis as `declined` in Q3 with its roadmap rationale. No new collar or gluing result.
