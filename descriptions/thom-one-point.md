Title: feat: the Thom space over a compact base is a one-point compactification

**WAITING** for the branch `claude/thom-map`, whose three commits come first in this one.

Roadmap: GeneralizedCohomology

This PR identifies the Thom space over a compact base with the one-point compactification of the total space. The base need not be Hausdorff. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "4.2 Thom spaces and their comparisons (G4.2)": "For compact Hausdorff B, Th ξ is the one-point compactification of the total space."

- `TauCeti.thomSpaceHomeomorphOnePoint`: for a vector bundle with continuous fibre norm and compact unit disc bundle, `Th(E) ≃ₜ OnePoint (TotalSpace F E)`. The class of `v / √(1 + ‖v‖²)` corresponds to `v`, and the basepoint to infinity.
- `TauCeti.continuous_onePointCollapse_iff`: the collapse of `M` along an open embedding `e : X → M` and a continuous map `g : X → V` is continuous exactly when `e (g⁻¹ K)` is closed for every closed compact `K`. Here `M` need not be Hausdorff. Main's `TauCeti.continuous_onePointCollapse`, for Hausdorff `M` and proper `g`, is now deduced from it.
- `Bundle.TotalSpace.radialHomeomorph`: for a continuous fibre norm, the radial compression on main is a homeomorphism from the total space to the open unit ball bundle.

Compactness of the disc bundle over a compact base is `TauCeti.compactSpace_discBundle` on main, for inner products on the fibres.

Not here: bases which are not compact.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. The compression is Mathlib's `OpenPartialHomeomorph.univUnitBall` on each fibre.
- Q2 Tau Ceti duplicates, on main and in open PRs: changed. The map to the one-point compactification is `TauCeti.onePointCollapse` on main. The theorem on main about its continuity needs a Hausdorff source, so the criterion was split off from its proof, instead of a second proof here. The library `formal-math-library/quantum-topology` has the special case of the complement bundle of a Madsen–Tillmann spectrum over a compact stage (`exists_homeomorph_onePoint` in `library/Canon/Lemmas/Checks/Spectra/ThomCompactification.lean`). Searched on main: `thomSpace`, `Thom space`, `smash`, `radialMap`, `ReducedSuspension`, `OnePoint`; in open PRs: "Thom space", "thomSpace", "Thom/Space.lean", "Thom collapse", "smash product", "one-point compactification bundle".
- Q3 Hypotheses: declined for continuity of the fibre norm — I have no counterexample with compact disc bundle. The others are kept because of counterexamples. The Hausdorff condition cannot simply be dropped from `continuous_onePointCollapse`: for the line with two origins `M`, the open embedding of one copy of `ℝ` and `g` the identity, the image of `[-1, 1]` is not closed. In the criterion the embedding has to be open and `g` continuous: for the inclusion of a point in `ℝ`, and for a discontinuous map `g` from `M = X = ℝ` to `ℝ` for which preimages of compact sets are closed, such as `x ↦ 1/x` with `0 ↦ 0`, the condition on closed sets holds and the collapse is not continuous. Compactness of the disc bundle: for the bundle of rank zero over `ℝ` the Thom space is `ℝ` with an isolated point, which is not compact. The base need not be Hausdorff.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 45 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
