Title: feat: glue functions with a regular value along a boundary diffeomorphism

Roadmap: TangentialBordism

Let two manifolds be glued along a diffeomorphism of their boundaries. The PR glues maps on the two sides, with control over regular values. It is a prerequisite of `TauCetiRoadmap/TangentialBordism/README.md`, "2.4 Collared witnesses (B1.2)": "Prove reflexivity, symmetry and transitivity by these witnesses, including their relative versions", and of `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "Use smooth separating hypersurfaces and collars".

- `BoundaryPushout.desc`, with `desc_inl` and `desc_inr`: continuous maps that agree along the seam glue.
- `BoundaryPushout.exists_contMDiff_isRegularValue`: if two smooth maps are, on the collars, the two halves of one smooth map `g` on `∂M × (-1, 1)`, the glued map is smooth. A value is regular for it if it is regular for the two maps at interior points and for `g` at the points of the seam.

Not here: the smooth structure on the glued manifold, which is on main and is used unchanged.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib does not glue manifolds along boundaries.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — read `Gluing/Boundary` on main: the charted space, the smooth inclusions of the interiors and of the bicollar are there and are used. `CapAttachment.desc` and `ComponentPushout.desc` glue continuous maps for other gluings. `Gluing/Boundary/DefiningFunction.lean` has functions on the glued manifold with regular value `0` along the seam (`BoundaryPushout.IsSeamDefiningFunction`); it does not glue two given maps. Searched the open PRs for boundary pushout: PL atlases and orientations.
- Q3 Hypotheses: checked — agreement on the collars: `f₁ = 0`, `f₂ = 1`; for smoothness `f₁ = 0` and `f₂` the depth, which agree on the seam. Regularity on the seam: two functions that are the square of the depth on the collars, at the value zero. Regularity in the interiors: a constant function on one side away from the collar. `k ≠ 0`: regular points use the derivative.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
