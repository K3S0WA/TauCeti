Title: feat: extend maps prescribed on a collar

Roadmap: TangentialBordism

A map that is prescribed on a collar of the boundary, and agrees with a global map from some depth on, is continuous or smooth. The PR is a prerequisite of `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)": "Prove invariance under changing a relative representative by an allowed collar homotopy", with the API item "Collar homotopies fix boundary values and give equivalent relative representatives". Relative bordism uses the following two applications to round corners.

- `IsCollar.exists_continuousMap_extend_id`: a family of self-maps of the collar that are the identity near its open end extends by the identity. `IsCollar.exists_homotopy_push`: a homotopy of `M` that fixes `N` and pushes the part of the collar of depth at most `1 / 4` to `N`.
- `SmoothCollar.contMDiff_extend`: the smooth version for a map on the collar and a global map to a manifold that agree at depth at least `1 / 2`.
- `SmoothCollar.exists_contMDiff_isRegularValue_one`: a smooth function `α ≥ 0` with regular value `1` which is zero near the boundary, and whose level set at `c ∈ [1, 2)` is the slice of the collar at depth `c / 8`.
- `SmoothCollar.isRegularPoint_of_comp_line`: a point is regular if the function has nonzero derivative along the collar line. `contMDiff_comp_slice` and `contMDiff_lift_slice`: slices of the collar are smooth with injective differential.

Not here: existence of collars, which is on main.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no collars. Looked for `Collar`, and for a gluing lemma for `Function.extend` along an open embedding with `ContMDiff`: nothing.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — read `Geometry/Manifold/Boundary/Collar` on main. `Topology.IsOpenEmbedding.exists_continuousMap_extend_id` and `SmoothCollar.globalDepth` are there and are used; `Collar/Deformation` deforms the collar itself, and `Collar/Retraction` pushes away from the boundary, not to it. Searched the open PRs for smooth collar extend: other statements.
- Q3 Hypotheses: checked — `N` compact: for `N = (0, 1)`, `M = [0, ∞) × ℝ` and the collar `(y, t) ↦ (t, y)`, a push of small depth is not continuous at the edge of the strip when extended by the identity. `r < 1`: for `r = 1` the condition on `G` is empty, and `G` constant gives a discontinuous map. `M` Hausdorff: used because a compact part of the collar has to be closed; it can fail in the interval with a doubled point. In `contMDiff_extend` the agreement `h`: `ψ = 0`, `g = 1`. In `isRegularPoint_of_comp_line`, `φ' ≠ 0`: `f = 0`; `f` differentiable at the point: a function smooth on the line but not differentiable; `k ≠ 0`: let `W = [0, ∞)` have a continuous collar whose depth function `d` is `1/2 + (w - 1/2)³` near `w = 1/2`, and let `f = d`. Along the collar line `f` is the depth, with derivative `1`, but `f` has derivative zero at `w = 1/2`. `∂W` compact in `contMDiff_extend`: for `∂W = ℝ` the collar lines over `y → ∞` can bend back and accumulate at an interior point outside the collar; take `g = 0` and for `ψ` a sum of bump functions of height one at depth `1 / 4` over the integers.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
