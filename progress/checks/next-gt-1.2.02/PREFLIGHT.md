# GT1.2.02 preflight — compactness of the ball complement

Canonical `GeometricTopology/README.md:333–334` requires the complement of an embedded open ball
in a compact boundaryless manifold to be compact. The existing pinned theorem
`Topology.IsOpenEmbedding.isCompact_ballExterior` at `Boundary/BallExterior.lean:151` already proves
the set-level statement: the exterior is closed because the embedded open ball is open, hence
compact in a compact ambient space. The remaining target is only the source/subtype packaging and
an ordinary downstream consumer, not a second compactness proof or any collar/gluing work.

Current upstream is `f37dc3d0950ab157386efe9387f2420642186724`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The file is unchanged from the preceding base and has
no `CompactSpace (ballExterior φ r)` wrapper. Exact open-PR searches for `isCompact_ballExterior`
and compact `ballExterior` returned zero; exact Intention searches for ball complement/ballExterior
returned zero. Intention #285's collar/full-gluing hold does not cover this standalone compactness
packaging.

Allocated clean worktrees at the exact base with canonical shared packages:

- Direction A: `pr/ball-exterior-compact`, `../verify-ball-exterior-compact`;
- Direction B: `al/ball-exterior-compact`, `../verify-ball-exterior-compact-alt`.

A packages the subtype instance directly from `isCompact_ballExterior` and the standard
`IsCompact`/`CompactSpace` equivalence. B independently checks the source-level wrapper and public
consumer, with any needed typeclass packaging rather than a duplicate theorem. Both must preserve
the exact `ballExterior φ r` carrier and use only `[CompactSpace X]` plus `hφ : IsOpenEmbedding φ`.
No collar or full-boundary-gluing declaration may enter the package. Disk at allocation is 66 GiB.
Launch follows now.
