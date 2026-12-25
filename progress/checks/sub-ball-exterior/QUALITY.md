# Quality pass — `pr/sub-ball-exterior` (GT1.2.01–1.2.04)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `830d94306a2cfa80168fb010433e30de69705202`.
- **Files and added lines:** 980 additions and three deletions across
  `Boundary/BallExterior.lean` (182 additions), `Boundary/BicollarSide.lean` (40), and
  `Boundary/BoundedBallExterior.lean` (758).
- **Description.** Constructs the literal bounded smooth-ball exterior with its radial atlas and
  boundary/interior API, packages compactness and connectedness for the ball exterior, and constructs
  the boundary-sphere diffeomorphism through the radial parametrization. The branch contains only
  GT1.2.01–04; no GT1.2.05–07 collar, independence or smooth-embedding addition is included.
- **Three checks on exact head:** changed-module warning-fatal build (**11,280 jobs**), exact-base
  lint (**208 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**216 declarations/zero violations**). All three exact-source warning-fatal replays, actual
  `long_lines.py`, and an ordinary-import consumer for the bounded atlas and all three ball-exterior
  results also pass. No full verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — compactness reuses `isCompact_iff_compactSpace`, connectedness
  reuses the frontier/sphere connectedness API, and the sphere packaging reuses the existing radial
  local-diffeomorphism and boundary inclusion APIs. The bounded construction applies the existing
  `IsBicollar.sideChartedSpace` to the literal complement rather than duplicating that atlas theorem.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream has only the distinct set-level
  compactness, frontier and radial APIs, not these four target declarations. Live exact searches for
  `compactSpace_ballExterior`, `connectedSpace_ballExterior`, `ballExteriorBoundaryDiffeomorph` and
  `boundedBallExteriorChartedSpace` all returned zero with `incomplete_results=false`.
- Q3 Hypotheses: declined — ambient noncompactness defeats compactness (`E=X=ℝ`, `φ=id`), dropping
  `hdim` fails on the real line, dropping preconnectedness fails on a disjoint union of planes, and a
  constant map defeats both the connectedness and radial-injectivity arguments. The radius, manifold,
  proper-space, Hausdorff and smooth-local-diffeomorphism inputs are retained for the exact statements;
  independent minimality counterexamples for `ProperSpace`, `T2Space`, positive radius and every
  bounded-atlas typeclass are not claimed.
- Q4 Section variables: checked — the compactness signature does not inherit later manifold or atlas
  variables; connectedness keeps its intended dimension and topology binders, and sphere/bounded
  declarations derive finite-dimensional and sphere-manifold data locally. Exact-base lint passes.
- Q5 Proofs of at most 50 lines: checked — the actual maxima are 48, 47 and 47 lines for
  `ballExteriorBoundaryDiffeomorph`, `contMDiffOn_interiorChart_symm_trans_collarChart` and
  `boundedRadialAnnulus_eq`. The conservative 51/53/53 reports include following documentation and are
  corrected in `proof-spans.log`.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
Existing collar and bicollar APIs are used, but no new collar-specific proof enters the permanent
TauCetiRoadmap#285 exclusion. All three files are below 1,250 lines and the branch adds 980 lines.
