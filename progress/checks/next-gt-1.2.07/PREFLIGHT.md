# GT1.2.07 preflight — neat smooth embedding and relative slice

Canonical `GeometricTopology/README.md:337–338` requires the ball-exterior inclusion into its
boundaryless ambient manifold to be a smooth embedding of a manifold with boundary. The queue's
local-flatness clause needs an API correction: `LocallyFlat/Smooth.lean:210–245` gives the correct
relative `IsSliceEmbedding` statement for an arbitrary source model with corners and a
boundaryless target. The ambient boundary is empty, so it cannot be equal to the intrinsic
boundary sphere. The halfspace-to-halfspace theorem in `LocallyFlat/Neat.lean` does not apply to
`𝓡 (n+1)` as the ambient model, and `IsLocallyFlat.of_isSmoothEmbedding` requires a boundaryless
source. The run explicitly targets `IsSmoothEmbedding` plus the induced relative
`IsSliceEmbedding`, not that false equality.

Current upstream is `0147d8665127319bb41bc35528494e8f81dd9ced`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. No relevant boundary-module or pin changed from the
preceding base. The existing source proves only smoothness of the subtype inclusion; no packaged
smooth-embedding result was found. Fresh exact PR and Intention searches for ball-exterior smooth
embedding/local flatness returned zero; responses are in `api/`.

Allocated at the exact base with canonical shared packages:

- Direction A: `pr/ball-exterior-embedding`, `../verify-ball-exterior-embedding`, direct
  chart/differential proof;
- Direction B: `al/ball-exterior-embedding`, `../verify-ball-exterior-embedding-alt`, a general
  side-of-bicollar immersion route followed by specialization.

Both must avoid GT1.2.05's administratively held collar construction and must not depend on the
unmerged GT1.2.04 helpers. Both must provide an ordinary consumer and Euclidean non-vacuity
check. Launched `smxykkhgd` with two Kimi/max members, 400 steps and 720 minutes.
