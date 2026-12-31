Title: feat: unoriented bordism in dimension zero
WAITING on `claude/bordism-group`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR computes the zeroth unoriented bordism group of any space `X`: it is the free `ℤ/2`-module on the path components. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)", check: "A finite collection of points in an infinite discrete space has finitely supported coordinates, not an arbitrary infinite product element."

- `BordismCycle.ofFinite`, `BordismCycle.point`, `BordismGroup.point`: finite families of points as cycles, and the class of a point.
- `BordismGroup.mk_eq_sum_point`: a class is the sum of the classes of its points.
- `BordismGroup.zeroEquiv : 𝔑₀(X) ≃+ (ZerothHomotopy X →₀ ZMod 2)`, with its values on points and on cycles; `point_eq_point_iff`.
- `BordismGroup.zeroEquivZMod`, `mk_eq_zero_iff_even_card`: for a path-connected space, for instance a point, the number of points modulo two is the only invariant.
- `BordismGroup.even_ncard_boundary_inter`: for a map from a compact Hausdorff 1-manifold to `X`, an even number of boundary points goes to each path component.

Not here: pairs, which are a separate PR; signs, for the oriented groups.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds, and no bordism groups.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the cycles and bordisms but no bordism groups. Searched it for `BordismGroup` and `RelBordismGroup`, and the open PRs for bordism with the words of this title: nothing. The parity of the number of boundary points is `even_ncard_boundary_euclideanHalfSpace_one` on main; it is used, not proved again.
- Q3 Hypotheses: checked — none on `X`. Path components cannot be replaced by connected components: the closed topologist's sine curve is connected, but has two path components.
- Q4 Section variables: checked — no change; unused ones are not in the statements.
- Q5 Proofs of at most 50 lines: checked — all are shorter.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
