WAITING FOR: claude/unreduced-cohomology (#68840) on main. Delete this line before opening.
Title: feat: attaching a cone to a CW complex along a subcomplex

Roadmap: GeneralizedCohomology

This PR shows that, for a subcomplex `A` of a Hausdorff CW complex `X`, the space `X ∪ CA` is a CW complex which is the union of the subcomplexes `X` and `CA`, that these meet in `A`, and that the cone `CA` is contractible. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct `Eⁿ(X) ≃ Ẽⁿ(X₊)` and `Eⁿ(X,A) ≃ Ẽⁿ(X/A)` for CW cofibration pairs, taking X/∅=X₊." It is a prerequisite of the second isomorphism: by excision the groups of `(X, A)` are those of `(X ∪ CA, CA)`, and `X ∪ CA → X/A` collapses a contractible subcomplex.

- `exists_cwComplex_union_contractible`: there are a Hausdorff CW complex `W`, subcomplexes `S` and `K` with `S ∪ K = W`, and a closed embedding `f : X → W` with image `S`, such that `f⁻¹(K) = A` and `K` is contractible. For `A` empty, `K` is a point.

The statement is an existence theorem because its use needs only these properties. `X` is not assumed to be finite or pointed.

Not here: the isomorphism of relative groups. The reduced mapping cone of a based map (`BasedTopologicalSpace.reducedMappingCone`, and #76296 for its description as a pushout) collapses the segment over the basepoint and needs a basepoint in `A`; the cone here also covers `A = ∅`.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no CW structure on a mapping cone or on a cone.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the CW structure is `IsPushout.cwComplexOfMapsToSkeletonLT` for the cylinder `relCWComplexCylinder` attached to `X` and a point, and `X` with a disjoint point is `ordinaryPairQuotient` for the empty subcomplex. The subcomplexes are `Subcomplex.ofIsClosed` of #68840. Main has CW mapping cones only of maps of spheres (`sphereMappingConeCWComplex`). Searched "mapping cone CW complex", "cone contractible subcomplex", "attach cone subcomplex" and "CWComplex cone" in the open PRs. #76512 compares the reduced mapping cone of an inclusion with the quotient and has no CW structure on the cone.
- Q3 Hypotheses: checked — `X` is a Hausdorff CW complex because Mathlib's CW complexes are subsets of a space and the cylinder structure on main is stated for Hausdorff spaces. `A` must be a subcomplex for some CW structure: `K` is closed, so `f⁻¹(K) = A` is closed, and for `X = [0, 1]` the set `S ∩ K` is a finite CW complex homeomorphic to `A`, so `A` cannot be a Cantor set.
- Q4 Section variables: checked — the lemmas which do not use the topology of `X` or the Hausdorff property omit them.
- Q5 Proofs of at most 50 lines: checked — the longest, that of the theorem, has under 50 lines. The attaching map, the description of the open cells and the contraction are private lemmas.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
