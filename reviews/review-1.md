# Review of 14 branches, night of 30 December 2026

Read-only review: nothing built, no tree changed. Proposed Lean marked (not compiled) must be built.
Statements were checked by reading. No false or vacuous theorem was found.
Not possible here: the file lists of other pull requests (API refuses them; only the search works), nLab and Ranicki's scans (network), Sakai's book (page/lemma numbers 1.3.1, 1.7.1, 1.7.4 to 1.7.8 not checked).
Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.

## 1. exact-braid: ready after the text fix
A. Description, Q3: the counterexamples are right but the objects of the exact sequences are misnamed.
   Replace from "In `exact_of_braid`" up to "The dual examples" by:
   "In `exact_of_braid`, `g ≫ f = 0`: `P₁ = P₂ = P₃ = B' = ℤ` with identities; the three sequences are `ℤ ⟶ ℤ ⟶ 0`, `0 ⟶ ℤ ⟶ ℤ` and `0 ⟶ 0 ⟶ ℤ`. In `exact_comp_right_of_braid`, `d ≫ l = 0`: `B' = A' = P₃ = X' = ℤ` with identities; the three sequences are `ℤ ⟶ ℤ ⟶ 0`, `0 ⟶ ℤ ⟶ ℤ` and `0 ⟶ ℤ ⟶ ℤ`, and `P₂ ⟶ P₃ ⟶ P₁'` is `0 ⟶ ℤ ⟶ 0`."
   (order h₁, h₂, h₃; checked by hand, now the text has e.g. "Third: X = P₂ = ℤ" although X = 0)
C. Braid.lean, References: the braid lemma has an owner. C. T. C. Wall, "On the exactness of interlocking sequences", L'Enseignement Math. A search confirms that the paper exists; I could not open it, so check content, volume and year before adding the line.
C. Description, first sentence: "when its maps compose to zero" is an assumption only in `exact_of_braid`; the other two assume `d ≫ l = 0` resp. `c ≫ v = 0`, part of the third (first) sequence, and derive that the composite vanishes. Optional: "(at one of the three kinds of term this has to be assumed)".
Roadmap quote correct. Mathlib#41318 exists, is open, title "long exact sequence of a triple".
Open: #76066 (tauceti-redteam) corrects descriptions on "triples" in AlgebraicTopology/Singular; the file list could not be read. Look whether it edits EilenbergSteenrod/Triple.lean.

## 2. pointed-quotient-adjunction: not ready
B. Reuse. `X/∅ ≅ X₊` is on main as `TopPair.ordinaryPairQuotientEmptyHomeomorph` (TopPair/Quotient.lean:235) with four simp lemmas, for every pair with empty subspace; the new file proves it again and Q2 does not mention it. PointedQuotient.lean:158-198: delete `quotientInclToAddBasepoint` and its lemma, and define (not compiled)
   `hom := ⟨⟨(Homeomorph.sumComm _ _) ∘ (ofTopCat X).ordinaryPairQuotientEmptyHomeomorph, by fun_prop⟩, by simp⟩`,
   `inv := ⟨⟨(ofTopCat X).ordinaryPairQuotientEmptyHomeomorph.symm ∘ (Homeomorph.sumComm _ _), by fun_prop⟩, by simp⟩`,
   inverse laws from `Homeomorph.symm_apply_apply` / `apply_symm_apply`. (Main has `X ⊕ PUnit`, `addBasepoint` has `PUnit ⊕ X`, hence sumComm.)
   Q2 gets: "`pointedQuotientInclIso` is `ordinaryPairQuotientEmptyHomeomorph` as a natural isomorphism of based spaces."
B. Placement. PointedQuotient.lean:143-154 (`fullyFaithfulToTopPair`, `Full`, `Faithful`) and 254-262 (`toTopPair_map` for homotopies) do not mention quotients. Move them after `toTopPair` in Topology/Category/BasedTopologicalSpace.lean, namespace `TauCeti.BasedTopologicalSpace` (this also removes `_root_`). `hom_ext_of_fst` is in TauCeti/Topology/Category/TopPair.lean: import it privately there, after checking for an import cycle.
B. Name. PointedQuotient.lean:256 `TopPair.Homotopic.toTopPair_map` has as first argument a `ContinuousMap.HomotopicRel`, so dot notation fails. Rename to `BasedTopologicalSpace.homotopic_toTopPair_map`; update lines 26 and the description, and in cw-pair-quotient PairQuotient.lean:109 `.toTopPair_map (…)` becomes `BasedTopologicalSpace.homotopic_toTopPair_map (…)`.
C. Description, Q5: "the longest has 40 lines" → "the longest has about 35 lines" (`Homotopic.pointedQuotient_map`).
Roadmap quote correct. No open pull request on this besides #68840.

## 3. predual-order: ready
C. Order.lean:118-126 `Submodule.IsPredual.eventually_norm_le` does not mention a predual: it is a fact on monotone nets in any C⋆-algebra. Move it outside `namespace Submodule.IsPredual` (private, e.g. before line 67) and shorten the call at line 150.
C. Main makes `E →L[𝕜] E` a `ConditionallyCompletePartialOrder` (InnerProductSpace/Positive/Monotone.lean, Vigier). A reviewer may ask why `WStarAlgebra.exists_isLUB_of_directedOn` is not in that form, and for greatest lower bounds. Add to "Not here": "greatest lower bounds, which follow by negation, and a `ConditionallyCompletePartialOrder` structure".
All Q3 examples verified. Roadmap quote correct. Merges cleanly with addc90d241. No open pull request overlaps (searched WStarAlgebra, predual, normal functional, Krein Smulian, state space).

## 4. projections-span: ready
No change required. The mathematics (ramps, p ≤ g ≤ 3a, the factor 2/3) and all Q3 examples hold. Merges cleanly with addc90d241. No duplicate: main has only `VonNeumannAlgebra.closure_span_isStarProjection`, as the text says.
C. Description, last paragraph: "which is in the pull request on its order" → the number once predual-order is open.

## 5. unreduced-homology: ready after the text fix
A. Description, Q1 is false: "It has no category of theories, no additivity and no CW pairs." Mathlib has both: `instance : Category (HomologyPretheory C c)` (EilenbergSteenrod.lean:86) and `HomologyPretheory.IsAdditive` (line 214). Replace by: "Mathlib's `TopPair.HomologyPretheory`, its category and its axioms (homotopy invariance, excision, exactness of pairs, `IsAdditive`) are for functors on all pairs of spaces. Excision there is for subsets of arbitrary spaces, and additivity is for spaces, not for pairs. There are no theories on CW pairs."
C. A closer roadmap sentence for the target is in the same section: "Shape unreduced homology after native `TopPair.HomologyPretheory` and its Eilenberg–Steenrod axiom interfaces, restricted to CW pairs". Put it first.
Quotes correct. May's page numbers not checked.

## 6. subcomplex-cone: ready
C. An existence theorem that hides the object is a pattern reviewers have refused before; the description gives the reason. Keep, but be ready to define `X ∪ CA`.
Statement true, also for A empty (K is a point). Q3 example correct. Longest proof 47 lines including the statement, under 50.

## 7. unreduced-triple: not ready
B. Placement. Two statements on pairs stand in files on triples: `TopPair.isCWPair_diag` (CWTriple.lean:32-37) → Topology/Category/TopPair/CWPair.lean after `isCWPair_ofInclusion`; `UnreducedCohomologyTheory.isZero_obj_of_isIso_map` (Unreduced/Triple.lean:157-169) → Unreduced/CohomologyTheory.lean.
B. File name. With the homology branch there would be Unreduced/Triple.lean, HomologyTheory.lean and HomologyTriple.lean, a shared first component `Homology`. Call the files Unreduced/Triple/Cohomology.lean here and Unreduced/Triple/Homology.lean in unreduced-homology-triple.
Quotes correct. #67564 also uses `TopTriple`.

## 8. cw-pair-quotient: ready once 2 is settled
Follow the rename of 2 at PairQuotient.lean:109. Otherwise nothing. The Q3 example (open interval in [0,1]) is correct.

## 9. unreduced-homology-splitting: ready
C. Q3, `[Balanced C]`: for short complexes alone it is needed. In topological abelian groups, 0 → ℤ → ℤ × ℝ_discrete → ℝ → 0 is exact with split first map and epimorphic second map, but ℤ × ℝ_discrete is not ℤ × ℝ. This does not come from a homology theory, so keep "declined" and, if wanted, add it.
The two examples in Q3 are correct, the quote too.

## 10. unreduced-homology-triple: ready after 7
B. File name as under 7: Unreduced/HomologyTriple.lean → Unreduced/Triple/Homology.lean; import at line 9 and "on main in `Unreduced/Triple.lean`" in the description change along.
B. `isZero_obj_of_isIso_map` (lines 99-101) is on pairs. It is deduced from cohomology, so it can go to Unreduced/HomologyTheory.lean once the cohomology form is in CohomologyTheory.lean.

## 11. cw-pair-quotient-iso: not ready
A. Trailing blanks in Unreduced/Quotient.lean, lines 180 (after `(g := 𝟙 A)`) and 183 (after `(g := 𝟙 B)`). `git diff --check` reports both; Mathlib's style linter refuses them. Delete the blanks.
C. Quotient.lean:168-171 `homotopic_incl_map` is a general fact on `TopPair.incl` (no theory in it). Move it, public, to Topology/Category/TopPair.lean as `TopPair.homotopic_incl_map`.
Statements true, both five-lemma examples verified, credit to Hatcher given at the proof.

## 12. bordism-trans: ready once #68838 is on main
A. Description, Q2: "declined … The search of open PRs was not run." It is run now. Replace the status by "checked" and the last sentence by: "Searched the open PRs for bordism, Bordant, cobordism, cobordant, SingularManifold, ComponentPushout and gluing along the boundary: only #68838, #76294 and #76299 concern bordisms, and none composes them."
C. "asks for gluing of witnesses": §2.4 also asks for collar-choice independence and relative versions; "Not here" names both. Good.
mathlib4#31350 read: `UnorientedBordism.trans` and the collar theorem are `sorry` there, as the text says.

## 13. bordism-group: ready after 12
A. Q2 as under 12: status "checked"; last sentence: "Searched the open PRs for BordismGroup, bordism group, unoriented bordism ring and Thom spectrum MO: nothing."
B. Scope. §3.1 says "using B1's small representatives" and §2.6 asks for the small-representative theorem "before defining a small quotient". The text names §2.6 but not that §3.1 itself wants it. Add after "asks for a small quotient": "and Section 3.1 builds on it; `Shrink` of this group is that quotient once smallness is proved".
Statements true, also for n = 0 and X empty. Q3 examples verified.

## 14. bordism-group-small: ready after 13 and #76294
A. Q2 as under 12: status "checked"; last sentence: "Searched the open PRs for bordism, BordismGroup and SingularManifold: #76294 is the only one on universes."
C. Small.lean:48-80: `BordismCycle.exists_diffeomorph_comp_eq` and `Bordant.of_diffeomorph` are not about the groups. A reviewer may want them in a file of their own, not in Bordism/Small.lean, which is about `SingularManifold` and does not import bordisms.
The three quotes are correct.

## Open pull requests searched (one query per 3 seconds)
braid, exact sequence of a triple, ordinaryPairQuotient, toTopPair, pointed quotient pair, WStarAlgebra, predual, normal functional, projections dense, span of projections, real rank zero, monotone complete, Krein Smulian, state space positivity, UnreducedHomologyTheory, homology theory CW pairs, CWPair, CWTriple, TopTriple, cone subcomplex CW, excision CW pair, five lemma relative, X/A quotient homology, homotopy extension collapse, bordism, bordism group, BordismGroup, Bordant, bordism transitive, cobordism, cobordant, SingularManifold, ComponentPushout, gluing. Only titles were seen, at most 8 per query.
