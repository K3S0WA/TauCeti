# Review of 24 branches (traces, reduced and unreduced theories, bordism as a theory), night of 31 December 2026

Read-only review: nothing built, no tree changed. Lean marked (not compiled) must be built first.
Heads reviewed: refs `fork/claude/<name>`, fetched 02:55 UTC; they were equal to the local branches. If the rebasing agent has pushed since then, the text findings still have to be compared with the new heads.
Statements first, then proofs. No false, vacuous or circular theorem was found.
Merge: `git merge-tree` with origin/main (9a5cc9ccf8): no conflict for 23 branches, **a conflict for canonical-trace**. That does not show that they compile there; groups 1 and 2 have older bases (454fb9bf9e, addc90d24).
Roadmap quotes: all exact (TracesOnCStarAlgebras, GeneralizedCohomology 1.2 and 1.3, TangentialBordism 2.6 and 3.3).
Not checked: the builds; page and item numbers in books and papers (none was opened); files of other people's pull requests (searched by title and text only).
"Jordan's library" = formal-math-library/quantum-topology at cc485809, paths below `library/`, searched by keyword in the declaration list; four of its files were opened.
Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.
All WAITING lines must be deleted before opening (not repeated below).

**Openable now:** trace-closed-domain, trace-regularization, trace-pedersen, trace-hilbert-algebra, quotient-excision. **After a rebase and a rebuild:** canonical-trace. All others wait.

Recurring A, called (Q3) below: by the template a Q3 line that admits a hypothesis without a counterexample must begin with "declined". Replace "- Q3 Hypotheses: checked —" by "- Q3 Hypotheses: declined —"; the rest of the line can stay unless another text is given.

## JORDAN'S LIBRARY: TWO THINGS TO DECIDE
1. **unreduced-mayer-vietoris: most of the sequence is proved there for axiomatic cohomology theories.** The class of theories is different (all topological pairs, values in abelian groups, excision when the closure of `U` lies in the interior of `B`), the connecting map is the same composite with the same sign.
   - Canon/AlgebraicGeometry/Spectral/ZariskiSpectrum/Boundary.lean: `mayerVietorisBoundary`.
   - Canon/Lemmas/ComplementaryLemmas/Spectral/KilledProducts.lean: `mayerVietorisBoundary_eq_zero_iff`, exactness at `Eⁿ(A ∩ B)`; also `isBoundaryLinear`, a product formula for the connecting map.
   - Canon/Lemmas/ComplementaryLemmas/SphereClass/MayerVietoris.lean: exactness at `Eⁿ⁺¹(X)` (`exists_mayerVietorisBoundary_eq`, `pull_mayerVietorisBoundary_subset`, `_compl`) and naturality in the space (`pull_mayerVietorisBoundary`).
   - Canon/Lemmas/ComplementaryLemmas/RepresentedTheory/MapsOfProducts.lean: `app_mayerVietorisBoundary`, naturality in the theory.
   - Not found there: exactness at `Eⁿ(A) ⊞ Eⁿ(B)`, the swap rule, two subcomplexes of a CW complex, abelian categories, homology of axiomatic theories, the Barratt–Whitehead sequence and the hexagon lemma in abelian categories.
   Neither version contains the other: excision for two subcomplexes is a different axiom. But by our rule it must not be opened as if the sequence were new. The coordinator decides whether to open it with the credit in 15, or to leave it for the migration.
2. **Group 3 rests on bordism-trans, which is held back until it is decided.** Seven of its eight branches contain it (all but homology-theory-nonnegative). Nothing in group 3 itself was found there: no relative bordism, exact sequences, compact support, infinite disjoint unions, or homology theory for bordism, and nothing on the unoriented group in dimension zero. Near: in the oriented case Canon/Bordism/Witnesses/WeightedCount.lean (`weightedCountHom : SingularBordismGroup X 0 →+ ℤ`) and Canon/Lemmas/FurtherTheorems/StableTheory/Proofs/Bordism/PointFilling.lean (`isBordantMap_emptyMap_points`: points with signed count zero over each point of `Z` bound). See 19.
Traces and groups 1 and 2 otherwise: only finite traces on II₁ factors, `IsTraceClass`, and definitions of reduced and unreduced theories (Canon/AlgebraicTopology/HomologyTheory/{EilenbergSteenrod,Reduced}.lean, `PointedQuotient`, `InclusionCofiber.collapseCone`). No equivalence of reduced and unreduced theories, no lower semicontinuous traces, no Pedersen ideal, no Hilbert algebras were found.

## OPEN PULL REQUESTS
No duplicate. Traces, Pedersen, Combes, Hilbert algebra: none. #75772 (Puppe sequence for homotopy classes) is named in reduced-pair-sequence. Bordism: only our #76294 and #76299. Mayer–Vietoris: our #76494; #67556 (families of subcomplexes are excisive, for singular chains) is about chains, not theories.

# Group 1: traces, and excision for quotients

## 1. trace-closed-domain: ready, openable now, first of the traces
Theorems, quote and Q3 counterexamples are right.
B. `closedDomain` is also the closure of `𝔫_τ`, since `𝔪_τ ⊆ 𝔫_τ ⊆ closedDomain`. Branch 2 needs exactly this. Add (not compiled; check the coercions):
   ```
   /-- The closure of the ideal `𝔫_τ` of square-integrable elements is the closed domain ideal. -/
   theorem closure_sqIntegrable (hτ : IsTrace τ) : closure (sqIntegrable τ) = hτ.closedDomain :=
     (closure_minimal hτ.sqIntegrable_subset_closedDomain hτ.isClosed_closedDomain).antisymm
       (by rw [coe_closedDomain]; exact closure_mono hτ.domain_subset_sqIntegrable)
   ```

## 2. trace-regularization: ready, openable now; better after 1 has landed
The result is stronger than the roadmap item (the trace need not be densely defined). Q3 counterexamples checked by hand: right.
B. `lowerEnvelope_eq_top` is stated with `hτ.sqIntegrableIdeal.topologicalClosure`. This is the same ideal as `closedDomain` of branch 1. If 1 lands first, state it with `x ∉ hτ.closedDomain`. If both are opened together, add to Q2 here:
   "The closure of `𝔫_τ` in `lowerEnvelope_eq_top` is also the closure of `𝔪_τ`; the pull request on the closed domain ideal gives it a name, and the statement will use that name when both are on main."

## 3. trace-pedersen: ready, openable now
No finding. All six counterexamples of Q3 are right.

## 4. canonical-trace: mathematics right; rebase first
A. Conflict in TauCeti/Analysis/OperatorIdeal/Family/TraceClass.lean: main gained `ContinuousLinearMap.comp_comp_mem_traceClass` (#74676) at the place where this branch adds two lemmas, and an entry in the same list of the module docstring. Keep both blocks and both entries; rebuild the file and its importers.
A. Q2 says that private helpers became public. The diff only adds two lemmas and no private lemma of main changes. Replace "changed — two private helpers became public lemmas of `Family/TraceClass.lean`, next to the same lemmas that exist for the logarithmic ideal." by:
   "checked — two general lemmas are added to `Family/TraceClass.lean`, next to the same lemmas that exist for the logarithmic ideal. For the Schatten scale main has `mem_finiteSubmodule_schattenOperatorGauge_of_rank_le` and `isCompactOperator_of_schattenGauge_lt_top`; the two lemmas are the case `p = 1`, stated for the trace-class family."
B. A reviewer may then ask to deduce the two lemmas from the Schatten ones. Do it if a comparison of the two gauges at `p = 1` is on main; otherwise say so in the same line.
C. Q3, "completeness of the spaces is needed to state the results": correct for the adjoint; leave it.

## 5. trace-hilbert-algebra: ready, openable now
Definition compared with Dixmier's axioms as I know them: `(x|y) = (y*|x*)`, `(xy|z) = (y|x*z)`, left multiplication bounded, products total. All four are there and nothing more. Takesaki's left Hilbert algebras are more general (`*` only closable); the text does not claim them.
A. (Q3) Three assumptions on the scalars follow from the axioms and are not mentioned. `StarModule 𝕜 𝔄`: `(cx)*` and `c̄x*` have the same inner product with every `y*`, by the first axiom. `SMulCommClass`: by the second axiom, `x(cy)` and `c(xy)` have the same inner product with every `z`. `IsScalarTower`: from these two by applying `*`. By the template a derivable hypothesis is a finding. Replace the line by:
   "- Q3 Hypotheses: declined — `StarModule 𝕜 𝔄`, `IsScalarTower 𝕜 𝔄 𝔄` and `SMulCommClass 𝕜 𝔄 𝔄` follow from the axioms and the injectivity of `𝔄 → H`. They are kept, since they say that `𝔄` is a ⋆-algebra over `𝕜`, and the operators on `𝔄` are linear maps only with them. Completeness of `H` is assumed only for the extended operators. Lower semicontinuity in the results on `𝔄_τ` is needed: the module docstring of `Trace/GNS/LowerSemicontinuous.lean` has a trace on `C₀((0,1])` with `π_τ = 0` and `Λ_τ ≠ 0`."
C. Docstring of the predicate: "Hilbert space `H`", but completeness is not assumed there. Write "inner product space `H`".

## 6. quotient-excision: ready, openable now
No finding. The four counterexamples of Q3 are right.

# Group 2: reduced and unreduced theories
**Signs: consistent.** `pairδ` and `unreducedδ` are the suspension isomorphism followed by pullback along `X/A → ΣA` (resp. `Σ(A₊)`), without a sign. On the pair `(CX, X)`: `boundary_cone` says that the boundary map followed by `Σ(X₊) → ΣX` is the class of `(t, x) ↦ [x, 1 - t]`. The reversal of `t` is there, and the suspension isomorphism of `toReduced` is defined by the same collapse. So the unit commutes with the suspension isomorphisms and the counit with the connecting maps, both without a sign. Homology is the opposite category; the suspension isomorphism is inverted, no sign.
**Additivity: right for infinite families.** The index type is any `ι : Type u`; products in cohomology, coproducts in homology, through the left adjoint `X/A`.
Descriptions say correctly what is not there: multiplicative theories and arbitrary pointed maps (roadmap 1.2 and 1.3 ask for both).
Several of these branches carry the commit 21609ab49a "local base: imports" and all prerequisites. Each has to be opened from a fresh branch on main with its own commit only.

## 7. reduced-pair-sequence: ready after the text; waits for #68840, #76296, #76349, #76512, reduced-mapping-cone-cw
A. (Q3) `exact_mappingCone` for cellular maps only: replace "checked — the basepoint must lie" by "declined — the basepoint must lie", and "Declined: `exact_mappingCone`" by "`exact_mappingCone`".
B. `exact_mappingCone` exists for cohomology only, while the pair sequence is given for both. Add the homology form by `op` as the other statements, or replace in "Not here": "relative groups." by "relative groups; exactness at the mapping cone in homology."

## 8. pair-mapping-cone: ready; waits for #76680, #76512
C. "Not here", replace "for a CW pair; this is in the next PR." by "for a CW pair."

## 9. cw-pair-boundary: ready; waits for 8, cw-pair-quotient, #76512
No finding. The Hawaiian earring example is right: `H₁` of the mapping cone is the reduced `H₀(A)`, countable.

## 10. reduced-to-unreduced: ready; waits for 6, 7, 9, #68840
No finding of severity A or B.
C. "Not here", delete "Only the first is needed next."

## 11. cone-cw-pair: ready after the text; waits for 9, 10, reduced-mapping-cone-cw
A. The WAITING line is incomplete. The code also uses `isIso_quotient_map_of_isHomeomorph`, which branch 10 adds, and the CW structure on the reduced mapping cone. Add `claude/reduced-to-unreduced` and `claude/reduced-mapping-cone-cw`.
A. (Q3) `exists_map_cone`.

## 12. unreduced-to-reduced: ready after the text; waits for 10, 11, unreduced-triple, cw-pair-quotient-iso
A. (Q3) abelian category.
C. `quotient_map_representative` is used only inside `descend`. Make it private, or merge it into `descend_map_quotient_map`.

## 13. reduced-unreduced-equivalence: ready after the text; waits for 12
A. (Q3) abelian category.
B. (with 14) The names go in opposite directions: `reducedEquivUnreduced` here, `unreducedHomologyEquivReduced` in 14. Name both by the same direction, for example `UnreducedCohomologyTheory.equivReduced` and `UnreducedHomologyTheory.equivReduced`, and take `.symm` in one of them (not compiled). If the direction in 14 is forced by the opposite category, say so in its docstring.

## 14. reduced-unreduced-homology: ready after the text; waits for 13, unreduced-homology
A. (Q3) abelian category.
B. Names, see 13.

## 15. unreduced-mayer-vietoris: decision first (Jordan, above); then waits for #76494, #68840, unreduced-triple
Exactness at the three middle terms, the second map `(a, b) ↦ a| - b|`, the connecting map (as in May, p. 147, by the roadmap) and the swap rule are right. The sign in the hexagon lemma agrees with Eilenberg–Steenrod I.15 as I know it.
A. Credit. Q2 names only main. Add to Q2, and the first sentence also to the References of MayerVietoris.lean:
   "The library of David Jordan and Shayne Longpre (formal-math-library/quantum-topology) has the connecting map for a cohomology theory on all topological pairs with values in abelian groups (`ComplementaryLemmas.mayerVietorisBoundary`), with exactness at `Eⁿ(A ∩ B)` and at `Eⁿ⁺¹(X)`, and naturality. Its excision axiom is about interiors; here the theory is on CW pairs, with excision for two subcomplexes and values in an abelian category. I did not find there exactness at `Eⁿ(A) ⊞ Eⁿ(B)` or the swap rule. No code is taken from it."
   The last sentence only if it is true.
A. (Q3) Replace the line by:
   "- Q3 Hypotheses: declined — `X = A ∪ B` is needed for excision, by which the connecting map is defined. In the ladder `x` has to be an epimorphism only, and `x'` an isomorphism, for the connecting map to be defined. The category is abelian for the diagram chases; I have no counterexample for a weaker assumption."
B. Two topics: the ladder and hexagon lemmas in `CategoryTheory/Abelian/CommSq/Ladder.lean` do not mention theories. They can be opened as soon as #76494 has landed, as their own pull request. They are also the part that Jordan's library does not have.
C. The description says that open covers "can be obtained" from this. Nothing here shows it. Replace "from which the one for open covers of the extended theory can be obtained" by "The one for open covers of the extended theory is not here".

## 16. unreduced-homology-mayer-vietoris: ready; waits for 15, unreduced-homology
Signs `(a, b) ↦ a + b`, `c ↦ (c, -c)` right; the composite is zero. The docstring says that May puts the sign on the other map.
B. Q3: say also here that the category is abelian, and begin with "declined", as in 15.

# Group 3: bordism as a homology theory
All except 23 wait for bordism-trans (held back) and bordism-group. The boundary sign is no issue, since `2x = 0`. Dimension zero (cycles are finite sets of points) and negative degrees (value zero, with `𝔑₀(X) → 𝔑₀(X, A)` surjective) are treated correctly. Additivity holds for infinite families: direct sum, by compactness.
B. (17, 18, 20) `⟨Subtype.val, continuous_subtypeVal⟩` is Mathlib's `ContinuousMap.subtypeVal _`, as in the previous review (not compiled).
B. (20, 24) The duplicate definition `excisionMap A B` = `mapSubtype B A` found in the previous review is still on the reviewed heads. DisjointUnion.lean and HomologyTheory.lean use it (`excisionMap_bijective`, `excisionMap_mk`, `mapSubtype_mk`, `excisionMap_bijective_of_subcomplexes`), so they change with it.

## 17. bordism-compact-support: ready after the text; waits for rel-bordism-group
Right without any condition on the topology of `X`. The example in Q3 is right: `[0, 1]` and its finite subsets.
B. Q3 names one hypothesis. Add: "Directedness in `exists_subset_subcomplex_of_isCompact`: two points, with the family of the two one-point subcomplexes, and `K` both points."
B. `RelBordismGroup.map_map` is public, the absolute form is the private `map_val_map_inclusion`. Add `BordismGroup.map_map` next to `BordismGroup.map_comp` and use it (not compiled):
   ```
   theorem map_map {Z : Type*} [TopologicalSpace Z] {h : C(Y, Z)} {g : C(X, Y)} {k : C(X, Z)}
       (e : ∀ x, h (g x) = k x) (a : BordismGroup.{u} n X) : map h (map g a) = map k a := by
     obtain rfl : h.comp g = k := ContinuousMap.ext e
     exact (DFunLike.congr_fun (map_comp h g) a).symm
   ```
B. The direct-limit lemma and the CW lemma are independent of bordism and can be opened now as small pull requests, if a roadmap target is named for them.

## 18. bordism-pair-isomorphism: ready; waits for rel-bordism-exact
B. Q3 treats only `A → B`. Add: "`X → Y` has to be an isomorphism too: for `A = B = ∅`, a point in a space of two points."

## 19. bordism-zero: ready after the text; waits for bordism-group
`𝔑₀(X)` is free over `ℤ/2` on the path components: right for every space. The topologist's sine curve is a right example.
A. Q3, "none on `X`", is false for `zeroEquivZMod` and `mk_eq_zero_iff_even_card` (path-connected), and `even_ncard_boundary_inter` has two hypotheses on `W`. Replace "checked — none on `X`." by:
   "checked — `zeroEquiv` has none on `X`. `zeroEquivZMod` and `mk_eq_zero_iff_even_card` need `X` path-connected: two points in different components do not bound. `even_ncard_boundary_inter` needs `W` compact, for `[0, ∞)`, and Hausdorff, for the interval with one end point doubled, which has three boundary points."
B. `even_ncard_boundary_inter` is about 1-manifolds, not about bordism groups. Move it to Boundary/OneDimensional.lean, after `ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one`, in that namespace.
B. Q2, add: "For oriented manifolds formal-math-library/quantum-topology has the homomorphism that counts points with signs (`weightedCountHom`) and that points with signed count zero over each point of a space bound; the unoriented group in dimension zero I did not find there."
C. Docstring of `BordismGroup.point`: `Ω₀(X)` → `𝔑₀(X)`, the notation of the description and of the later files.

## 20. bordism-disjoint-union: ready after the text; waits for 17, 18, rel-bordism-excision, rel-bordism-triple
B. Q3 gives a counterexample for one of three hypotheses of `map_bijective_of_isOpenEmbedding`. Add: "`g` an open embedding: the continuous bijection `[0, 1) → S¹` with `A = B = ∅`, in dimension one, goes from `0` to `ℤ/2`. `A = g⁻¹(B)`: the identity of `[0, 1]` with `A = ∅` and `B = [0, 1]`, in dimension zero."
C. Reference to Milnor without pages: 337–341 (from memory; check).

## 21. rel-bordism-zero: ready; waits for rel-bordism-exact, 19
No finding.

## 22. rel-bordism-small: ready; waits for rel-bordism-group, bordism-group-small
B. The proof repeats that of the absolute case (`copy`, `copy_mk`, `copy_copy`, `copy_self`, `copy_add`). Q2 says so honestly, but a reviewer can ask for one proof: the absolute statements are the case `A = ∅` by `emptyEquiv`. Name this possibility in Q2 with the reason for not using it (the absolute groups come first in the order of files).

## 23. homology-theory-nonnegative: ready after one change; waits for #68840, unreduced-homology only
It does not depend on bordism-trans and can go before the rest of the group.
B. `[Abelian C]` is stronger than what the proof uses, and Q3 does not mention it. `UnreducedHomologyTheory` asks for zero morphisms only, and the lemmas used (`ShortComplex.exact_iff_epi`, `exact_of_isZero_X₂`) ask for a preadditive category with a zero object. Replace `[Abelian C]` by `[Preadditive C] [HasZeroObject C]` (not compiled), and "with values in an abelian category" in the description by "with values in a preadditive category with a zero object". If it does not compile, begin Q3 with "declined" and name it.

## 24. unoriented-bordism-theory: ready after the text; waits for 20, bordism-subcomplexes, 23
The connecting map is the boundary followed by the identification of the image of `A` with `A`, as the docstring says. Values are in `AddCommGrpCat.{u + 1}`, also stated.
A. Credit. The roadmap (end of 3.3) says who has the theorem. Add to the References, and one sentence to the description:
   "* D. S. Freed, *Bordism: Old and New*, Lecture 12, and H. Miller, *Notes on Cobordism*, Chapter 1, §4, Theorem 4.2, for the fact that bordism is a generalized homology theory. Miller deduces it from the Thom spectrum; the proof here is geometric, as in Conner and Floyd."
B. The quoted target contains "triple long exact sequences" and "Mayer–Vietoris". Add: "The triple and Mayer–Vietoris sequences are in earlier pull requests; here is the part that makes a theory."
C. `ofRange` is private and `unorientedBordismTheoryObjEquiv_δ` asks for a map `r` with the same property. The docstring says which map it is; that is enough.

# ORDER
Now: 1 (then 2), 3, 5, 6; 4 after the rebase.
Group 2, after the open prerequisites (#68840, #76296, #76349, #76512, #76680) and their unopened successors: 8 and 7; 9; 10; 11; 12; 13; 14. The ladder and hexagon lemmas of 15 after #76494; the rest of 15 and 16 after the decision on Jordan's library.
Group 3: 23 after #68840 and unreduced-homology. Everything else after the decision on bordism-trans: 19; 17, 22; 18; 21; 20; 24.
