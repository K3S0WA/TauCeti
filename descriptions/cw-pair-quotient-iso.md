WAITING FOR: claude/unreduced-homology, claude/cw-pair-quotient and claude/subcomplex-cone, all on main. Delete this line before opening.
Title: feat: the relative groups of a CW pair are those of its quotient

Roadmap: GeneralizedCohomology

This PR proves that, for an unreduced cohomology theory `E` on CW pairs with values in an abelian category, the collapse `(X, A) ⟶ (X/A, *)` induces an isomorphism `Eⁿ(X/A, *) ≅ Eⁿ(X, A)`, natural in the pair, and the dual statement for homology. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.2 Reduced/unreduced comparison (G1.2)": "Construct `Eⁿ(X) ≃ Ẽⁿ(X₊)` and `Eⁿ(X,A) ≃ Ẽⁿ(X/A)` for CW cofibration pairs, taking X/∅=X₊." The reduced group is here `Eⁿ(X/A, *)`. For `A` empty, `X/A` is `X` with a disjoint basepoint, which gives the first isomorphism.

- `UnreducedCohomologyTheory.quotientIso`, `UnreducedHomologyTheory.quotientIso`: the natural isomorphisms. `isIso_map_quotientAdjunction_unit_app` is the statement for one pair.
- `isIso_map_of_isIso_map_ambient_of_isIso_map_subspace`: the five lemma for maps of CW pairs.
- `isIso_map_of_homotopyEquiv`: a map of CW pairs whose maps of ambient spaces and of subspaces are homotopy equivalences induces isomorphisms of relative groups. The homotopies need not be homotopies of pairs.
- `TopPair.homotopic_incl_map`, in `TopPair.lean`: homotopic maps of spaces are homotopic as maps of the pairs `(X, ∅)`.

The proof is that of Hatcher, Section 2.1, with `X ∪ CA`: excision, and the collapse of the contractible cone.

Not here: a reduced theory in the sense of `ReducedCohomologyTheory` made from `E`, with its suspension isomorphisms, and the converse construction.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. The five lemma is Mathlib's `Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the homotopy equivalence `X ∪ CA → X/A` is `HasHomotopyExtensionProperty.collapseHomotopyEquiv`, and the map is glued by `ContinuousMap.glueClosedEmbeddings`. The homology statements are deduced from cohomology with values in the opposite category. Searched "collapse quotient relative cohomology isomorphism", "good pair quotient homology", "relative homology quotient CW pair" and "homotopy equivalence of pairs five lemma" in the open PRs, and `isIso_map_of_homotopyEquiv` and `isIso_map_of_isIso` on main.
- Q3 Hypotheses: checked — excision and exactness are axioms of the theory, and both are used. In the five lemma both hypotheses are needed: the map (point, ∅) ⟶ (point, point) is an isomorphism on ambient spaces, and the map (point, point) ⟶ (disk ⊔ point, point) is an isomorphism on subspaces, and neither induces an isomorphism in ordinary cohomology. Declined: they are asked for in all degrees, although degrees `n - 1` and `n` suffice, since every use has them in all degrees. The category is abelian for the five lemma; I have no counterexample for a weaker assumption.
- Q4 Section variables: checked — the lemmas on homotopy invariance are stated before `[Abelian C]`.
- Q5 Proofs of at most 50 lines: checked — the longest has under 45 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
