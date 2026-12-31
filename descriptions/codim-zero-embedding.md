Title: feat: extend functions along smooth embeddings of codimension zero

Roadmap: TangentialBordism

Let `ι : M → B` be a smooth embedding of a manifold `M`, which may have a boundary, in a manifold of the same dimension. The PR is a prerequisite of `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)", "Construct relative cycles and bordisms on pairs": there the two cycles are embedded with codimension zero in the boundary of the bordism, and functions and homotopies on a cycle have to be extended to that boundary.

- `IsSmoothEmbedding.isLocalDiffeomorphAt_of_isInteriorPoint`: `ι` is a local diffeomorphism at interior points. `IsSmoothEmbedding.interiorDiffeomorph`: the diffeomorphism from the interior of `M` onto an open subset of `B`.
- For `M` compact: a smooth function on `M` that is zero near `∂M` extends by zero to a smooth function on `B` (`contMDiff_extend_zero`), and a nonzero regular value of the function is a regular value of the extension (`isRegularValue_extend_zero`).
- For `M` compact: a homotopy of maps `M → M` which is the identity on `∂M` at all times extends by the identity to `B` (`continuous_extend_snd`).

Not here: isotopies and tubular neighbourhoods.

Quality pass:
- Q1 Mathlib duplicates: checked — looked for `IsLocalDiffeomorphAt` together with `IsImmersion`, `finrank` and interior points: Mathlib has the inverse function theorem for maps with invertible derivative, not this consequence.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the local diffeomorphism for injective derivatives (`ContMDiffOn.isLocalDiffeomorph_comp_subtypeVal_interior`), not for smooth embeddings. `Manifold.IsImmersion.isLocalDiffeomorph` is for a source without boundary; here the source may have boundary, and the statement is at interior points. No extension of functions by zero along an embedding. Searched the open PRs for codimension zero embedding: #76483 is about frontiers of embedded manifold interiors, by invariance of domain; it is topological and has no extension of functions.
- Q3 Hypotheses: declined — equal dimensions: a point in a line. `x` interior: `0` in `[0, 1] ⊂ ℝ`. `M` compact: `(0, 1) ⊂ ℝ` and the function `1`. `B` Hausdorff: `[-1, 1]` in the line with two origins and a bump function at one origin. `α` zero near the boundary: `[0, 1] ⊂ ℝ` and the function `1`. `v ≠ 0` for regular values: the extension is zero, hence singular, outside the image. `R` the identity on the boundary: the constant homotopy to `1 / 2` on `[0, 1] ⊂ ℝ`. `1 ≤ n`: declined; the proof is by the inverse function theorem, and I have no counterexample for `n = 0`.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
