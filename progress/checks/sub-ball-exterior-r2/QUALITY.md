# Quality pass — `pr/sub-ball-exterior-r2` (second-note TauCeti#70405 repair)

- **Roadmap:** `Roadmap: GeometricTopology`; GT1.2.01–1.2.04.
- **Original PR head:** `50a4fbd34cf2534d48b41206531178d9e1361f5e`.
- **Merged upstream base:** `017645e1e702a05c75900a92601120c608b8fde3`.
- **Upstream merge:** `72a9c37eff0c45c7cebc7363b8197073a349221c`.
- **Exact repair head:** `23d6fe21e8491c9414c7f7f907f27d62661768f8`.
- **Scope:** +974/−4 across six `TauCeti/` files. The new
  `Geometry/Manifold/LocalDiffeomorph/Ball.lean` has 56 lines.
- **Description.** Moves the open-ball and radial-parametrization API to canonical general
  modules, generalizes the bounded exterior from `∞` to `k`, derives the dimension `Fact`
  internally, replaces membership `change` steps by rewrites, and makes the four requested
  exposure/privacy edits in `BallExterior.lean`. The original smooth statements are recovered by
  specializing `k := ∞`. No compatibility wrappers or new collar/gluing declarations were added
  by this repair.
- **Exact-head checks:** 11,974-job changed-module warning-fatal build, six exact-source replays,
  exact-base lint (299 declarations/13 environment linters/no findings), native LocalAxioms
  (310 declarations/zero violations), ordinary-import consumer with finite-`C¹` applications and
  27 standard-only axiom reports, and a negative consumer for both newly private names. Actual
  long lines pass. The final merge-tree with accepted #70406 is conflict-free.

Quality pass:
- Q1 Mathlib duplicates: checked — searched the pinned Mathlib for the moved names and defining
  constructions. The new API specializes or extends `OpenPartialHomeomorph.univBall` to its
  literal `openBall` codomain; no existing declaration supplies that codomain API or its norm and
  sphere characterizations. The local-diffeomorphism proof reuses Mathlib's calculus rather than
  restating it.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream-main and alternative-branch
  searches found no second copy. Live open-PR searches found only TauCeti#70405 itself for the
  moved radial names and zero for `unitBallParameter`; details are in `duplicate-search.md`.
- Q3 Hypotheses: declined — dropped `InnerProductSpace` to `NormedSpace` for the algebraic,
  norm, and topological radial API, retained it for the smooth local-diffeomorphism theorem, and
  derived the dimension `Fact` in the proof. `1 ≤ k` occurs only on the open-embedding,
  bicollar/local-diffeomorphism, and atlas path; `k ≤ ∞` occurs only where the smooth radial API
  is specialized. Counterexamples for the principal retained numerical hypotheses are below.
  Independent minimality counterexamples for inherited `ProperSpace`, `T2Space`, and every atlas
  typeclass are still not claimed, as in the original Q3 report.
- Q4 Section variables: checked — pure set/range/compactness declarations omit manifold and
  boundaryless variables; topology/manifold variables are retained only where their statements or
  constructions need them. Exact-base lint reports no unused-argument finding.
- Q5 Proofs of at most 50 lines: checked — actual maxima are 48 lines for
  `ballExteriorBoundaryDiffeomorph`, 45 for `contMDiffOn_interiorChart_symm_trans_collarChart`,
  and 43 for `boundedRadialAnnulus_eq`; all others are shorter. The conservative 51/51/49 reports
  include following documentation or namespace lines and are resolved in `proof-spans.log`.

Principal Q3 counterexamples:

- `unitBallParameter_pos`: at `R = 1`, `unitBallParameter R = 0`, so positivity fails.
- `norm_univBallToOpenBall_lt_one_iff`: at `R = 1`, `x = 0`, the left side is true but the right
  side is `0 < 0`.
- `norm_univBallToOpenBall_eq_one_iff`: at `R = 1`, `x = 0`, the left side is `0 = 1` while the
  right side is `0 = 0`.
- `univBallToOpenBall_image_sphere`: at `R = 1` in a nontrivial space, the source sphere has
  radius zero while the target is the nonempty unit sphere.
- `boundedRadialBicollar` and its radius lemmas: `R = 1` makes the parameter zero and breaks the
  radial time/radius characterization at `t = 0`. The final dimension form uses `R = 1 + δ`, so
  `δ = 0` gives the same failure and `hδ` cannot be dropped.

The requested `@[simp]` additions were tested and **not retained**: scoped lint rejected
`mem_imageOpenUnitBall_iff` because its left side is not in simp normal form, and proved
`boundedRadialBicollar_apply` by simp, making it a duplicate simp rule. The failure log is
`scoped-lint-simpNF-failure.log`; final lint passes after removing only those two attributes.
