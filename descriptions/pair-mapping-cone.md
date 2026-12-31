WAITING FOR: #76680 (pointed-quotient-adjunction, for the functor `(X, A) ↦ X/A` to based spaces) and #76512 (pair-connecting), both on main. Delete this line before opening.
Title: feat: the mapping cone of a pair of spaces

Roadmap: GeneralizedCohomology

For a pair `(X, A)`, with `A` possibly empty, this PR constructs the based map from the reduced mapping cone of `A₊ ⟶ X₊` to `X/A` which collapses the cone, natural in the pair, and shows that `A₊ ⟶ X₊ ⟶ X/A` is, up to isomorphism, the sequence of the based pair of `X₊` and the image of `A₊`. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct `Eⁿ(X) ≃ Ẽⁿ(X₊)` and `Eⁿ(X,A) ≃ Ẽⁿ(X/A)` for CW cofibration pairs, taking X/∅=X₊." It is a prerequisite: the connecting map of the relative theory comes from this mapping cone.

- `TopPair.pointedQuotientι`, `TopPair.pointedQuotientπ`: the maps `A₊ ⟶ X₊ ⟶ X/A`; the first is an embedding (`isEmbedding_pointedQuotientι`).
- `TopPair.pointedQuotientRangeIso`, `TopPair.pairQuotientRangeIso`: `A₊` is its image `B` in `X₊`, and `X/A ≅ X₊/B`.
- `TopPair.coneToPointedQuotient`: the collapse of the cone, with its values on `X₊` and on the cone, its naturality, and its comparison with `reducedMappingCone.toPairQuotient`.
- `BasedTopologicalSpace.isoOfHomeo`: a homeomorphism preserving basepoints is an isomorphism of based spaces.

Not here: that the collapse is a homotopy equivalence for a CW pair; this is in the next PR.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no reduced mapping cone and no quotient `X/A` with basepoint.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the mapping cone, its map `desc` and the collapse for based pairs are used from the prerequisites. Searched "cohomology theory", "homology theory", "reduced unreduced", "Puppe", "excision" and "mapping cone" in the titles of the open PRs, and "isoOfHomeo" on main.
- Q3 Hypotheses: checked — none beyond a pair of spaces, that is an embedding `A ⟶ X`. For an injective map which is not an embedding `A₊ ⟶ X₊` is not one either.
- Q4 Section variables: checked — one variable, the pair, used by all.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
