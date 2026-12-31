WAITING FOR: claude/predual-star (which waits for #76631 and #74043) and claude/projections-span (#76632) on main. Then keep only the last commit of the branch. Delete this line before opening.
Title: feat: multiplication in a W⋆-algebra is separately weak-⋆ continuous

Roadmap: VonNeumannAlgebras

This PR proves that multiplication by a fixed element, on either side, is weak-⋆ continuous in a C⋆-algebra with a predual, without representing it on a Hilbert space. Target: `TauCetiRoadmap/VonNeumannAlgebras/README.md`, "V4.Core — duality and the easy normality direction": "separate weak-star continuity of multiplication before representation".

- `Submodule.IsPredual.comp_mul_mem` and `comp_mul_flip_mem`: a predual contains `x ↦ φ (a * x)` and `x ↦ φ (x * a)` with `φ`. So multiplication preserves weak-⋆ limits, with no bound on the net (`tendsto_const_mul`, `tendsto_mul_const`).
- `Submodule.IsNormalRepresentation`: a representation is normal with respect to a subspace of the dual if its matrix coefficients belong to this subspace. `Submodule.IsPredual.isNormalRepresentation_gns`: the GNS representation of a positive functional in the predual is normal. This is what Sakai's theorem and the uniqueness of the predual use.
- Two lemmas on earlier notions. `Submodule.IsPredual.norm_le_of_tendsto`: closed balls about zero are closed under weak-⋆ limits. `NonUnitalStarAlgHom.isNormalRepresentation_of_dense_span`: a representation is normal with respect to a closed subspace of the dual if its matrix coefficients lie in it for vectors in a set with dense span.

The proof is Sakai's (*C\*-algebras and W\*-algebras*, §1.7): since projections span a dense subspace (#76632), it suffices to multiply by a projection `e` from the left. If `v` tends to `w` with `e * v = v` and `‖v‖ ≤ r`, let `c = (1 - e) * w`; then `‖v + t • c‖² ≤ r² + t² ‖c‖²`, and in the limit `(1 + t)² ‖c‖² ≤ r² + t² ‖c‖²` for all `t ≥ 0`, so `c = 0`. The passage from bounded nets to membership in the predual is the criterion of #74043.

Separate weak-⋆ continuity of the multiplication was proved in Lean before, in Jireh Loreaux's project LeanOA (https://github.com/j-loreaux/LeanOA, `LeanOA/Ultraweak/Multiplication.lean`). No code of it was used.

Not here: uniqueness of the predual, Sakai's theorem.

Quality pass:
- Q1 Mathlib duplicates: checked — searched Mathlib for `WStarAlgebra`, `predual`, `Sakai` and `UpperScottContinuous`: it has the class `WStarAlgebra` with no results on it, and no predual as a subspace of the dual. Searched also for lower semicontinuity of the dual norm: Mathlib has closedness of balls in `WeakDual`, not for a subspace of the dual.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — searched main and the titles and texts of open PRs for predual, WStarAlgebra, Sakai, ultraweak, "weak-star" with multiplication, "Jordan decomposition" and "normal functional". Main has separate continuity for the ultraweak topology on operators only. Main's `VonNeumannAlgebra.IsNormalFunctional` is for functionals on a von Neumann algebra on a Hilbert space, not for representations of an abstract algebra. #68839 has compactness of balls and cluster points for preduals; `norm_le_of_tendsto` stands next to them.
- Q3 Hypotheses: declined — in the private `mul_eq_of_tendsto` the bound on the net, which the final theorem removes. The others are kept with counterexamples. `P.IsPredual`: for `A = ℂ²` and `P` spanned by `(1, 1)`, multiplication by `(1, 0)` leaves `P`, and the constant net `(1, -1)` tends to `0` on `P` while its products with `(1, 0)` do not; the trace on `ℂ²` has GNS representation with the matrix coefficient `δ₀`, not in this `P`. `φ ∈ P` and `ω ∈ P`: a Banach limit on `ℓ^∞`, with `a = 1` and with the cyclic vector. In `norm_le_of_tendsto`: `P = 0`; a net that leaves the ball. In `isNormalRepresentation_of_dense_span`: `P` not closed: `c₀` on `ℓ²`, the finitely supported functionals and the standard basis; `D` not spanning: one basis vector and `P` spanned by its functional.
- Q4 Section variables: checked — the linter reports no unused ones; the order is an argument of the GNS statement only.
- Q5 Proofs of at most 50 lines: checked — the longest is `mul_eq_of_tendsto`, about 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
