# GT1.2.04 preflight — boundary-sphere diffeomorphism

Canonical `GeometricTopology/README.md:333–334` requires the boundary of the complement of an
embedded open ball to be diffeomorphic to the round sphere through the embedding, using the radial
atlas and not merely identifying the underlying boundary set.

Current upstream is `0c107738cf41dbb01542771565f7d1bd4499418c`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The relevant files are unchanged from the preceding
base. `boundary_ballExteriorChartedSpace` identifies the boundary set with `φ '' sphere 0 r`;
`contMDiff_sphereBicollar` and `isLocalDiffeomorph_sphereBicollar` provide the radial smooth data,
but no packaged boundary-sphere `Diffeomorph` declaration exists. Exact PR searches for
`boundary_ballExteriorChartedSpace` and `sphereBicollar` diffeomorphism returned zero; exact
Intention searches for ball-complement sphere and boundary-sphere diffeomorphism returned zero.
Intention #285's collar/full-gluing hold does not cover this standalone identification.

Allocated clean worktrees at the exact base with canonical shared packages:

- Direction A: `pr/ball-exterior-sphere`, `../verify-ball-exterior-sphere`;
- Direction B: `al/ball-exterior-sphere`, `../verify-ball-exterior-sphere-alt`.

A constructs the radial restriction directly and proves it bijective and smooth with a smooth
inverse. B independently packages the same boundary identification through the bicollar/side-chart
API, checking the exact manifold-boundary subtype and unit-sphere target. Both must return an actual
`Diffeomorph`, not `IsLocalDiffeomorph`, set equality, or homeomorphism, and provide a downstream
application. No collar/full-boundary-gluing theorem may be added. Disk at allocation is 77 GiB.
Launch follows now.
