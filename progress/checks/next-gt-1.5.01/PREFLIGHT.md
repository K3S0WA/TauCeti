# GT1.5.01 preflight — uniqueness through tubular neighbourhoods

Canonical `GeometricTopology/README.md:581–583` and Needs 631–633 require any two tubular
neighbourhood identifications of an embedding to be isotopic through tubular neighbourhoods. The
run requires the time-dependent identification data, not equality of underlying open images and
not the later ambient-diffeotopy theorem GT1.5.06. A common shrunk zero-section domain is allowed
and generally necessary; endpoint maps must be the original two identifications restricted to it,
with all open/star-shaped/open-embedding/zero-section/radial-continuity fields preserved.

Current upstream is `4439b07132087ce79efeeea6c9398909eb6a6baf`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Relevant recent Riemannian changes do not supply this
theorem. `IsTubularNeighborhood` supplies the topological interface and radial contraction;
`TubularNeighborhood/Shrinking.lean`, normal-bundle existence and smooth-isotopy extension are
available to consume. Current searches found no tube-uniqueness declaration.

Fresh exact searches for tubular/normal-bundle isotopy and tube/tubular uniqueness returned zero
open PRs and Intentions; responses are in `api/`. No GT1.2.x unmerged helper or held collar target
is used. The zero-section canonical model supplies an ordinary non-vacuity check.

Allocated at the exact base with canonical shared packages:

- Direction A: `pr/tubular-uniqueness`, `../verify-tubular-uniqueness`, radial/common-domain
  comparison using range inclusion after shrinking and fibre-wise inverse interpolation;
- Direction B: `al/tubular-uniqueness`, `../verify-tubular-uniqueness-alt`, linearized normal data
  and smooth-isotopy extension packaged into time-dependent tubular data.

Launched `smxyuhwxc` with two Kimi/max members, 400 steps and 720 minutes. GT1.5.02/03/06 and the
other tube targets are explicitly out of scope.
