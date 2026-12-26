# Quality pass — `pr/sub-ball-exterior-boundary-sum-r1`

Quality pass:
- Q1 Mathlib duplicates: **checked** — chart and sphere searches found no duplicate two-region
  exterior atlas or boundary sum. The proof uses `contMDiffAt_symm_of_mem_maximalAtlas` and
  `NormedSpace.sphere_nonempty` directly, reuses the existing smooth-bicollar construction, and
  deletes the redundant wrappers.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — the exact-base searches found no
  competing declaration. Live GitHub searches for `BallExteriorBoundarySum.diffeomorph` and
  `disjoint_ambient_radial` returned zero with `incomplete_results=false`; the member's broader
  construction search found only #70406. `Boundary/BallExterior.lean` is preserved for #70405.
- Q3 Hypotheses: **declined** — no independent counterexamples are supplied for the
  model/topological instances, positive radius, smoothness/local-diffeomorphism premise or
  `k ≤ ∞`; these are the construction's roadmap assumptions. Retained nonempty ambient boundary is
  specifically **declined** because the roadmap states that case, not because it is mathematically
  necessary, and occurs only in `nonempty_boundary`. Interior range is checked by a radial chart
  meeting the ambient boundary, which can put one point in both summands. `hφd`/`hk` were removed
  from `nonempty_boundary`; `hX` was removed from `diffeomorph` and all four dependent APIs.
- Q4 Section variables: **checked** — full ordinary-import signatures confirm the weakened APIs;
  exact-base lint and the warning-fatal replay report no unused-section/argument findings.
  Finite-dimensional and sphere-manifold data remain locally derived.
- Q5 Proofs of at most 50 lines: **checked** — the independent audit checks 72 declarations with
  maximum span **50**. The actual long-line check passes and the new file has 1008 lines, below the
  1250-line cap.

No collar or gluing result was introduced. No full verifier, external CI or public GitHub action is
claimed by this local quality pass.
