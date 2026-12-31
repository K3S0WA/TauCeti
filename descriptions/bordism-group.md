Title: feat: define the unoriented bordism groups of a space
WAITING on `claude/bordism-trans` (transitivity). Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR defines the unoriented bordism groups of a space. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.1 Bordism quotient (B2.1)": "Construct zero, addition and inverses by geometric witnesses", "all abelian group laws, pushforward identity/composition and homotopy invariance", and "2ΩO=0 by a cylinder".

- `BordismGroup n X`: closed smooth Hausdorff `n`-manifolds with a continuous map to `X`, up to bordism. It is an abelian group under disjoint union; the zero is the empty manifold and every class is its own negative.
- `BordismGroup.add_self`: twice any class is zero.
- `BordismGroup.mk_eq_zero_iff`: a class is zero exactly when the manifold is the boundary of a compact smooth Hausdorff manifold with a map to `X` that extends the given one. The groups of the empty space are zero.
- `BordismGroup.map`: the homomorphism induced by a continuous map, with `map_id` and `map_comp`. Homotopic maps induce the same homomorphism (`map_eq_of_homotopic`), so a homotopy equivalence induces an isomorphism (`congr`).

On universes: the manifolds range over `Type u`, so for `X : Type v` the group lies in `Type (max (u + 1) v)`, and the file says so. Section 2.6 of the roadmap asks for a small quotient, and Section 3.1 builds on it; `Shrink` of this group is that quotient once smallness is proved. That it is small in `Type v` and does not depend on `u` is a separate PR, which needs #76294.

Not here: the computation in dimension zero, orientations and other structures, relative groups, products.

Quality pass:
- Q1 Mathlib duplicates: checked — looked for `Bordism` and `Bordant`: Mathlib has only `SingularManifold`. The open proposal leanprover-community/mathlib4#31350 defines the same group as `uBordismClass` and leaves some group laws and transitivity open; it is credited in the file, no code is taken from it.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main was searched for `BordismGroup`, `Bordant` and `Cobordant`: no declaration, only the word in two docstrings of #68838. The algebraic groups in `Algebra/Homology/Involution/Poincare` and the generators in `AlgebraicTopology/OrientedBordism` are other objects. Searched the open PRs for BordismGroup, bordism group, unoriented bordism ring and Thom spectrum MO: nothing.
- Q3 Hypotheses: checked — kept with a counterexample in dimension 0, where a point is not bordant to the empty manifold and points in two components of `X` are not bordant. `mk_eq_zero_of_isEmpty`: a point. `X` empty for the vanishing of the group: `X` a point. `mk_eq_mk_of_diffeomorph`: a point and the empty manifold without the diffeomorphism, two points of a discrete space without the compatibility. `map_eq_of_homotopic`: the two maps from a point to a space with two points. `lift` and `lift_mk`: the number of points is not a function of the class.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
