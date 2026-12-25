# Quality pass — `pr/sub-ball-exterior-boundary-sum` (GT1.2.08)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `d79b7326604fa226583dc5c79a01c8616bb9352a`.
- **Files and added lines:** 947 in `Boundary/BallExteriorBoundarySum.lean`.
- **Description.** Constructs the two-region atlas of a coordinate-ball exterior with ambient boundary
  and proves that its boundary is the disjoint union of the ambient boundary and the round sphere.
  It supplies both inverse computations, nonemptiness and ambient/radial disjointness, with no
  dependency on the preceding GT1.2.01–04 additions.
- **Three checks on exact head:** changed-module warning-fatal build (**11,278 jobs**), exact-base
  lint (**127 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**132 declarations/zero violations**). The exact-source warning-fatal replay, actual
  `long_lines.py`, and an ordinary-import consumer for the diffeomorphism, both inverse computations,
  nonemptiness and disjointness also pass. No full verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — the construction reuses the sphere/cylinder and
  local-diffeomorphism inverse APIs, ambient chart changes and the boundary-chart characterization.
  No existing declaration supplies this two-region atlas or boundary-sum diffeomorphism.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the existing ball-exterior construction
  assumes a boundaryless ambient manifold and has no ambient-boundary sum. Live exact searches for
  `BallExteriorBoundarySum.diffeomorph` and `disjoint_ambient_radial` returned zero with
  `incomplete_results=false`.
- Q3 Hypotheses: checked — `hφ` supplies radial injectivity and the open atlas, `hφd` supplies the
  smooth transitions, `hr` defines the positive-radius sphere and side, and `hk : k ≤ ∞` is inherited
  from the radial local-diffeomorphism theorem. Interior range is necessary for ambient/radial
  disjointness: without it an ambient boundary point can meet the deleted sphere. The explicit
  nonempty ambient-boundary argument preserves the source statement and supplies non-vacuity.
- Q4 Section variables: checked — the full signatures retain exactly the normed/inner-product,
  dimension, Hausdorff, half-space chart and manifold instances, with explicit `hφ`, `hφd`, `hk`, `hr`,
  interior range and ambient-boundary nonemptiness. Finite-dimensional and sphere data are derived.
- Q5 Proofs of at most 50 lines: checked — all 72 declarations/abbreviations have conservative span at
  most 50 lines. Chart transitions, boundary identification and the final packaging remain separate.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The direct construction adds no GT1.2.04 or GT1.2.05–07 declaration and respects the permanent #285
exclusion. The file is below 1,250 lines and the branch adds 947 lines.
