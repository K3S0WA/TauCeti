# GT1.2.08 preflight — exact disjoint-union boundary

Canonical `GeometricTopology/README.md:339–340` requires the boundary of the complement of a ball
embedded in the interior of a manifold with nonempty boundary to be the disjoint union of the
ambient boundary and the embedded sphere. The run requires an actual `C^k` `Diffeomorph` to
`(𝓡∂ (n + 1)).boundary X ⊕ Metric.sphere 0 1`, with inverse formulas on both summands, not merely
a frontier/set equality. The exterior remains a subtype of the original `X`, retaining its
ambient boundary; the radial ball must land in the interior by an explicit range or lifted-map
hypothesis.

Current upstream is `0147d8665127319bb41bc35528494e8f81dd9ced`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Existing `Boundary/BallExterior.lean` assumes a
boundaryless ambient model and cannot be quoted directly. Relevant available APIs include the
boundaryless interior manifold, radial side charts, and `boundarySumDiffeomorph`; none alone
constructs the two-region exterior atlas or its boundary diffeomorphism.

Fresh exact PR/Intention searches for ball-exterior boundary sums and interior embedded balls found
no claimant. Two broad PR hits were inspected: #54055 concerns framed-knot surgery
reparameterization and #60787 concerns reduced action for curve pieces; neither constructs this
target. Raw responses are in `api/`. GT1.2.05 remains held by #285; this target constructs neither
a `SmoothCollar` nor a gluing/double API and does not use unmerged GT1.2.04/GT1.2.07 helpers.

Allocated at the exact base with canonical shared packages:

- Direction A: `pr/ball-exterior-boundary-sum`, `../verify-ball-exterior-boundary-sum`, direct
  two-region atlas and boundary-diffeomorphism construction;
- Direction B: `al/ball-exterior-boundary-sum`, `../verify-ball-exterior-boundary-sum-alt`, lifted
  interior/radial construction combined with the original ambient boundary through model transport.

Launched `smxynelea` with two Kimi/max members, 400 steps and 720 minutes. Both must provide public
computation rules for `.inl` and `.inr` and ordinary consumers showing both components and their
disjointness/non-vacuity.
