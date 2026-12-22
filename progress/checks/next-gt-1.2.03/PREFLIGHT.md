# GT1.2.03 preflight — connectedness of the ball complement for n≥2

Canonical `GeometricTopology/README.md:333–334` requires the complement of an embedded open ball
in a connected boundaryless manifold to be connected when the model dimension is at least two.
This is stronger than centre-puncture connectedness and must use the entire open ball and its
sphere frontier.

Current upstream is `1bdd5e16ef6a897e8ad9b7de873fcd610f6d9515`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. `BallExterior.lean` is unchanged and has no
connectedness declaration. Exact open-PR searches for `pathConnectedSpace_puncture`,
`isPreconnected_puncture` and connected `ballExterior` returned zero; exact Intention search for
connected ball complement returned zero. Intention #285's collar/full-gluing hold does not cover
this standalone topology result.

Available APIs include:

- `Topology.IsOpenEmbedding.frontier_ballExterior`, identifying the exterior frontier with the
  embedded sphere;
- `TauCeti.isPreconnected_compl_of_isPreconnected_frontier`, showing that an open set with
  preconnected frontier has preconnected complement;
- Mathlib `isPreconnected_sphere`/`isConnected_sphere` for real rank greater than one;
- radial/annular APIs such as `TauCeti.isPreconnected_setOf_le_norm_sub_le` for an independent
  decomposition.

Direction A (`pr/ball-exterior-connected`, `../verify-ball-exterior-connected`) uses the frontier
characterization and packages an explicit nonempty `ConnectedSpace` witness. Direction B
(`al/ball-exterior-connected`, `../verify-ball-exterior-connected-alt`) investigates a radial or
annular proof without merely duplicating A. Both must preserve the exact `ballExterior φ r` carrier,
`1 < Module.rank ℝ E`, `hφ : IsOpenEmbedding φ`, positive radius, and a nonempty subtype witness; no
centre-puncture substitution or collar/gluing declaration is allowed. Disk at allocation is 60 GiB.
Launch follows now.
