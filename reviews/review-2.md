# Review of 15 branches (second round), night of 30 December 2026

Read-only review: nothing built, no tree changed. Lean marked (not compiled) must be built first.
Statements were checked by reading. No false or vacuous theorem was found.
Merge: `git merge-tree` of all 15 branches with origin/main (9a5cc9ccf8) has no conflict. That does not show that they compile there; the base 454fb9bf9e is older.
Roadmap: every sentence quoted from a roadmap in the 15 descriptions is in the named README word for word. Most Thom descriptions quote only a section title; see 3.
Not possible here: files of other pull requests (API refuses; titles and descriptions come from the search only).
"Jordan's library" = formal-math-library/quantum-topology, paths below `library/`. Its declaration list was searched, and the files named below were opened.
Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.

## 1. trace-class-duality: ready after the text fix
A. Description, Q2 is out of date. Main now has `TauCeti.SchattenClass.tracePairing` (Analysis/OperatorIdeal/Family/Schatten/TracePairing.lean:83): for every conjugate pair including the endpoints, `X ↦ Tr (X ·)` is an isometric embedding of `S_p` in the dual of `S_q`. For `p = ∞` these are the compact operators only. Replace in Q2 "Main has the inequality … and both are used." by:
   "Main has the isometric embedding `SchattenClass.tracePairing` of `S_p` in the dual of `S_q`; at `q = 1` it covers the compact operators. New here are all bounded operators, surjectivity and the formula for the inverse. Main also has `SchattenClass.dense_setOf_rank_le`, density of the finite-rank operators; here it is the rank-one operators whose span is dense, with a series that attains the norm. The inequality `enorm_trace_comp_le_mul_nuclearENorm` and the series `exists_hasSum_rankOne_of_mem_traceClass` are used."
   (`dense_setOf_rank_le` is stated for all `1 ≤ p ≤ ∞`.)
B. TraceClass/Dual.lean, module docstring, after the first paragraph: "For compact `X` this is the case `p = ∞`, `q = 1` of `TauCeti.SchattenClass.tracePairing`."
B. Reuse. Dual.lean, private `comp_mem_finiteSubmodule_traceClass`: main has `ContinuousLinearMap.comp_comp_mem_traceClass` (Family/TraceClass.lean:97). After rebasing, replace the three-line proof by (not compiled)
   `by simpa using X.comp_comp_mem_traceClass T.mem_finiteSubmodule (.id 𝕜 E)`.
Jordan's library: only characterisations of trace-class operators (Canon/Lemmas/ComplementaryLemmas/TraceClass/{Basic,HilbertSchmidt}.lean); no duality, no `WStarAlgebra`. Mathlib: none. Main has no `WStarAlgebra` instance for `B(H)`.

## 2. predual-weak-star-closed: ready
No finding of severity A or B. The counterexamples of Q3 are right.
C. #74043 (Dixmier–Ng) and #76293 (retracts, conjugate spaces) are still open. By their descriptions none of the statements here is in them, as Q2 says. They extend the same theory of `Submodule.IsPredual`, so a rebase may be needed.
Jordan's library: nothing on preduals of Banach spaces.

## 3. thom-map: ready (improve the quote first)
B. Description, Target: "the functoriality of `Th`" is a paraphrase. Replace by: "\"The Thom space `Th ξ = D(ξ)/S(ξ)` of a real vector bundle with metric is natural for bundle maps that are isometric on fibres\"." The words are in G4.2, API (broken over a line there).
C. The branch has three commits; open it as one pull request with one commit title.
C. No lemma `thomSpaceπ` followed by `thomSpaceMap` as an equation of maps, only on points. Add one if a later file needs it.
Jordan's library: `thomSpaceMap` for its own one-point model (Canon/AlgebraicTopology/ThomSpace/Basic.lean, Canon/AlgebraicTopology/Spectrum/HInfinity/ThomClass.lean:`g.thomSpaceMap`, with continuity as a hypothesis `hg`). Not the disc/sphere quotient, and not a duplicate of these statements.

## 4. thom-collapse: ready (improve the quote first)
B. Description, Target: replace "and the collapse map in \"5.2 …\"" by: "and \"5.2 Geometric duality adapter (G5.2)\": \"construct the unframed collapse `S^N→Th ν` here by collapsing the tube complement\"." The order "independence of embedding, stabilization and metric" of G5.2 is rightly under "Not here".
C. Geometry/Manifold/TubularNeighborhood/Collapse.lean:52 `zeroSection_mem_discBundle_of_riemannianBundle` is public and repeats `zeroSection_mem_discBundle` (Thom/Collapse.lean:54). Its docstring gives the reason (slow instance check for the normal bundle), and it occurs in the statement of `normalCollapse_apply` (line 162), so it cannot simply be private. The reuse rubric dislikes thin wrappers; add the reason to Q2 so that a reviewer sees it.
C. Thom/Collapse.lean:114 `thomSpaceCollapse_infty` could be `simp`. Lines 148 and 155 (`isClosedEmbedding_comp_val_discBundle`, `isOpen_image_norm_lt_one`): the names do not say that `Φ` is a tube, i.e. an open embedding of the total space.
Main's changed `Thom/Tube/Basic.lean` and `NormalSpace/Riemannian.lean` do not overlap (docstrings; one lemma on normal classes).
Jordan's library: collapses onto one-point compactifications and for particular spectra (Canon/AlgebraicTopology/Spectrum/Equivariant/HomotopyGroups.lean `collapse`, …/DoubleCoset.lean `WideEmbedding.collapse`); no collapse onto the Thom space of a normal bundle found.

## 5. principal-homotopy-invariance: not before a decision
A. **Jordan's library has the paracompact case.** Canon/Lemmas/Topology/CoveringHomotopy.lean: `IsPrincipalBundle.exists_continuousMap_smul_of_homotopy` (covering homotopy theorem over a normal paracompact base) and `IsClassifyingMap.homotopic_iff_exists_homeomorph` ("Principal bundles are classified by homotopy classes", same base). Canon/Lemmas/Topology/NumerableBundle.lean `IsPrincipalBundle.exists_partitionOfUnity_trivialization` is the content of `IsNumerable.of_paracompactSpace`. Numerability is defined in Canon/Topology/FiberBundle/Principal.lean and …/Numerable.lean.
   Not found there: the statement for numerable bundles over an arbitrary space, the extension of a given equivalence over `X × [0, 1]` (`IsNumerable.exists_equiv_pullback_eq`), and associated bundles as Hurewicz fibrations. The proof is also different (sections of an associated bundle and Dold's theorem, not a partition argument).
   My reading: the main theorems are more general and are not in that library, so the rule "must not be opened" does not hit them as stated. This has to be decided, since the case of paracompact bases is there. If it is opened, add to Q2:
   "The library `formal-math-library/quantum-topology` (`library/Canon/Lemmas/Topology/CoveringHomotopy.lean`) proves the covering homotopy theorem for principal bundles over normal paracompact bases. Here the base is arbitrary and the bundle numerable, and a given equivalence is extended; no code was taken from it."
   The last clause only if true. Main has this form of reference already, e.g. GroupTheory/BruhatTits/Iwasawa.lean:55.
B. One topic per pull request. Seven files, 635 new lines; pullbacks and products of partitions of unity and `pullbackId/Comp/Congr` are independent of the theorem. A first pull request with PartitionOfUnity/Basic.lean, Principal/Pullback.lean and Principal/Prod.lean would be easy to review.
B. Q2, last sentence: "no open PR on it was found". #76292 (equivariant maps to Milnor's join are unique up to homotopy) names the same target, the classification of numerable bundles. Add: "#76292 concerns the uniqueness of classifying maps and has no homotopy invariance."
C. Commit title has no "feat:". Same for 6 and 7.
Q1 confirmed: Mathlib's `PartitionOfUnity` has no pullback or product. `compContinuousMap` is right as a name.

## 6. contractible-fibre: ready after the text fix
A. Topology/Homotopy/HurewiczFibration/ContractibleFiber.lean:308-310. The docstring claims more than the theorem: that `s ∘ p` is homotopic to the identity *through maps over `B`* is not in the statement (`⇑h = p ∧ ∀ b, p (h.symm b) = b`); the proof discards it (`obtain ⟨H, -⟩`). Replace the docstring by:
   "/-- **Dold's theorem: a numerable bundle with contractible fibre is a homotopy equivalence.** The homotopy inverse of `p` can be taken to be a section `s`. A homotopy from `s ∘ p` to the identity through maps over `B` is given by `TauCeti.exists_homotopy_lift_of_contractible_fiber`. -/"
B. Line 326 `FiberBundle.exists_homotopyEquiv_proj` drops the section, which the general theorem has. Statement (not compiled): `∃ h : TotalSpace F E ≃ₕ B, ⇑h = π F E ∧ ∀ b, π F E (h.symm b) = b`; proof: end with `exact TauCeti.exists_homotopyEquiv_of_contractible_fiber ρ (trivializationAt F E) fun b ↦ (subset_tsupport _).trans (hρ b)`. Then add to the docstring ", with a section as homotopy inverse".
C. Line 203 `exists_countable_numeration` (private) is a second passage to a countable partition next to `IsNumerable.of_partitionOfUnity` of branch 5. If 5 lands first, no change is forced (maps here have no group), but say it in Q2.
Q3 is honest. Roadmap quote exact.
Jordan's library: not there. Nearest: Canon/Lemmas/Topology/IBundleHomotopyEquiv.lean `exists_homotopyEquiv` (interval bundles over compact Hausdorff bases) and Canon/Lemmas/Topology/EquivariantGluing.lean `exists_continuousMap_prod_smul_of_partitionOfUnity` (the same idea of extending from where a function is 1, for equivariant maps out of a principal bundle into a contractible space).

## 7. equivariant-extension-cw: must not be opened as it stands
A. **Jordan's library already proves the last theorem, in two ways, and much of the first.**
   - `PrincipalBundle.exists_equivariantMap_of_cwComplex` (Principal/CWComplex.lean:109). Canon/Lemmas/CobordismLurie/TopologicalEquivariant/CellSection.lean:222 `CobordismLurie.TopEq.exists_equivariant_section`: an equivariant `q : W → P` onto a principal bundle over a Hausdorff CW complex, along which maps extend from spheres to discs, has an equivariant section. `W = P × Z` gives the theorem. Also Canon/Lemmas/Topology/EquivariantGluing.lean:366 `exists_continuousMap_smul_of_partitionOfUnity`: an equivariant map to every contractible space, for a numerable principal bundle, hence over CW complexes (paracompact). Both assume a topological group; ours needs only a continuous inversion.
   - The lifting theorem `exists_lift_of_forall_closedBall` (CWComplex/Classical/Lift.lean). Canon/Lemmas/ComplementaryLemmas/CWExtension.lean:62 `exists_extension_of_cells` with the relation `R x e := (p e = f x)` gives it for a CW complex relative to a subcomplex. Canon/Lemmas/ComplementaryLemmas/RealizedMap/CWLift.lean:46 is an absolute version.
   - Not found there: a relative CW complex with arbitrary base `A`, and so `exists_equivariantMap_eqOn_of_relCWComplex`; the sections of `Q ×_G Z` over a subset. For manifolds instead of CW complexes a relative version is in Canon/Lemmas/FurtherNotions/FilledBordism/EquivariantExtension.lean.
   Either do not open, or, if it is decided that the relative statement justifies a pull request, delete `exists_equivariantMap_of_cwComplex` with its bullet in the description and in the module docstring, and add to Q2: "The library `formal-math-library/quantum-topology` has equivariant sections over CW complexes (`library/Canon/Lemmas/CobordismLurie/TopologicalEquivariant/CellSection.lean`) and cellwise extension from a subcomplex (`library/Canon/Lemmas/ComplementaryLemmas/CWExtension.lean`). Here the complex is relative to an arbitrary base."
A. Reuse. FiberBundle/Associated/EquivariantMap.lean:100 `Bundle.TotalSpace.exists_eq_mk` is Mathlib's `Bundle.TotalSpace.range_mk` (Data/Bundle.lean:94) read at a point. Delete it. In Principal/CWComplex.lean:90 and 101 use (not compiled) `(TotalSpace.range_mk _).ge h : ∃ v, TotalSpace.mk _ v = y`; the equations `he`, `ht` are then reversed, so `(g.continuous.congr he)` becomes `(g.continuous.congr fun y ↦ (he y).symm)`, and likewise for `ht`.
B. EquivariantMap.lean:41-53 `mulActionOfRight`, `mulActionOfRight_smul`, `continuousSMul_mulActionOfRight` concern actions only. Main has the opposite passage in Algebra/Group/Action/LeftToRight.lean (type synonym `LeftToRightAction`, right action from a left one). A reviewer will ask to place the definition next to it; at least mention the file in Q2.
C. The refactor of Extension.lean is good (57 lines of induction less, statements unchanged) and could be a pull request by itself with Lift.lean, but see the second point above.
Open pull requests: #76492, #76493, #76349, #76350 change CW files nearby; no equivariant extension found.

# Waiting branches (last commit only)

## 8. ultraweak-weak-star: ready when 1 is on main
No finding of severity A. Nothing on this in Jordan's library, nor in open pull requests ("ultraweak": 0).
C. After rebasing use `ContinuousLinearMap.trace_sum` and `comp_comp_mem_traceClass` of main where they fit.

## 9. von-neumann-predual: ready when 1, 2 and 8 are on main
B. Below its last commit is a merge commit (8ed33da872). Cherry-pick d71021532a on a new branch from main; do not rebase the merge.
B. Main has `VonNeumannAlgebra.IsNormalFunctional`, and since the base also `isNormalFunctional_of_eq_tsum_inner` and `isNormalFunctional_of_continuousOn` (VonNeumannAlgebra/NormalFunctional/CompletelyAdditive.lean). A reviewer will ask for the relation: the members of `M.predual` are the normal functionals. If not proved, add under "Not here": "that the members of the predual are the normal functionals of `VonNeumannAlgebra.IsNormalFunctional`".
Jordan's library: only that normal maps have coefficients `∑ ⟪ξᵢ, x ξᵢ⟫` (Canon/Lemmas/FurtherNotions/VonNeumann/NormalHomLaws.lean `isNormalMap_iff`); no predual.

## 10. thom-suspension: ready when 3 is on main
B. Description, Target: replace ": the suspension of Thom spaces." by ": \"`Th(ε^r⊕ξ)≃S^r∧Th ξ=Σ^rTh ξ`\"."
C. Topology/Category/BasedTopologicalSpace/ReducedSuspension.lean:133 `@[expose, implicit_reducible]` has no stated reason. The file and its neighbours use the same attributes (line 51), and the recursive `thomSpaceTrivialPiProdIso` needs `iteratedReducedSuspension (r + 1)` to unfold in its type. Add to the docstring: "It is exposed because isomorphisms such as `TauCeti.thomSpaceTrivialPiProdIso` are defined by recursion on `r`."
C. `_zero` is `simp`, `_succ` is not: say why in a comment, or make both.
Jordan's library: only continuous structure maps for Madsen–Tillmann spectra, no homeomorphism.

## 11. thom-one-point: ready when 3 is on main
B. Description, Target: add the quote "\"For compact Hausdorff B, Th ξ is the one-point compactification of the total space.\"". Q3 already says that the base need not be Hausdorff; put that in the first paragraph too.
B. The private continuity proof repeats main's `continuous_onePointCollapse` for a source that is not Hausdorff. Q2 says so. Expect the request to drop the Hausdorff hypothesis from main's theorem instead of proving it again here.
Jordan's library: a special case, Canon/Lemmas/Checks/Spectra/ThomCompactification.lean `exists_homeomorph_onePoint` (complement bundle of a Madsen–Tillmann spectrum over a compact stage). Mention it in Q2. The statement for general bundles is not there.

## 12. thom-smash: ready when 3 is on main
B. Description, line 7: replace ": the products of Thom spaces." by ": \"External products satisfy `Th(ξ⊠η) ≃ Th ξ ∧ Th η`, naturally and coherently.\" Coherence is not here."
B. Description, line 10: "It is a continuous bijection with no condition on the spaces" is too strong; the projections of the two bundles are assumed continuous. Replace by "It is a continuous bijection for bundles with continuous projections, with no further condition on the spaces."
C. Both factors of `SmashSpace` are in one universe, because of `TopPair`. Say it in the docstring.
Jordan's library: defines `Topology.SmashProduct` (Canon/AlgebraicTopology/Spectrum/…) and proves `OnePoint A ∧ OnePoint B ≃ₜ OnePoint C` (Canon/Lemmas/Topology/OnePointSmash.lean `smashHomeomorph`). No smash product of Thom spaces of external sums found. Main and Mathlib have no smash product of two topological spaces.

## 13. thom-norm: ready after the text fix, when 3 is on main
A. Description, Target: "independence of the metric" is not in 4.2. The words are in 5.2, about duality. Replace the target by: "Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, \"5.2 Geometric duality adapter (G5.2)\": \"Prove independence of embedding, stabilization and metric\"; this is the part on the metric for the Thom spaces of 4.2, up to homeomorphism."
B. Q1 "checked — no change" does not say what was searched. Write: "checked — Mathlib has no Thom spaces and no disc bundles; I looked for radial rescaling of bundle isomorphisms." (the last clause only if done).
Jordan's library: only a radial homeomorphism for one model (Canon/Bridge/Proofs/StableHomotopy/ThomModel.lean `radialHomeomorph`).

## 14. predual-jordan: not ready (text), and waits for 9
A. Description, Q2 is false: "No decomposition of functionals on operator algebras was found." Main has it, since before the base: Analysis/CStarAlgebra/PositiveLinearFunctional/Decomposition.lean, "Jordan and four-positive decompositions of bounded functionals", with `ContinuousLinearMap.exists_sub_positiveContinuousLinearMap_of_map_star` (`φ = ω₁ - ω₂`, `‖ω₁‖ + ‖ω₂‖ = ‖φ‖`, on every C⋆-algebra) and `exists_four_positiveContinuousLinearMap`. Those do not say that the parts are in the predual; this is what is new. Replace the sentence by:
   "Main has both decompositions for bounded functionals on a C⋆-algebra (`ContinuousLinearMap.exists_sub_positiveContinuousLinearMap_of_map_star`, with `‖ω₁‖ + ‖ω₂‖ = ‖φ‖`, and `exists_four_positiveContinuousLinearMap`), by Hahn–Banach. It does not give positive parts in the predual. Here the parts are in the predual, and the norm is an infimum that is not shown to be attained."
   Add the same two sentences to the module docstring of Predual/Positive.lean.
A. Same line: #75137 is described wrongly. By its description it compares the real parts of two normal functionals below a positive operator, and assumes neither positive. Replace by: "#75137 proves local domination of one normal functional by another; it has no decomposition."
B. Main's theorems have `ω₁ ω₂ : A →P[ℂ] ℂ`. Here positivity is spelled out as `∀ x, 0 ≤ x → 0 ≤ a x`. A reviewer will ask for the same form (not compiled):
   `∃ a b : M.toStarSubalgebra →P[ℂ] ℂ, (a : StrongDual ℂ _) ∈ M.predual ∧ (b : StrongDual ℂ _) ∈ M.predual ∧ φ = a - b ∧ a 1 + b 1 < r`.
Jordan's library: nothing.

## 15. predual-separable: ready when 9 is on main
C. The private `coefficient` is close to main's `VonNeumannAlgebra.innerLinearMap` (NormalFunctional.lean), the linear map `x ↦ ⟪ξ, x η⟫`; build it from that, or say that a continuous linear map is needed.
C. `Predual/Positive.lean` and `Predual/Separable.lean` next to `Predual.lean`: main has the same pattern (TraceClass.lean, TraceClass/), no change needed.
Jordan's library: nothing.

## Open pull requests searched
"trace class", tracePairing, predual, "von Neumann algebra", ultraweak, WStarAlgebra, "mk_symm trace dual", "Thom space", Thom, smash, "Pontryagin-Thom", "reduced suspension", "tubular neighborhood", numerable, "principal bundle", "homotopy invariance" bundle, "homotopic pullbacks isomorphic", "Hurewicz fibration", contractible fibre, "homotopy equivalence" fibre bundle, Dold, equivariant CW, "relative CW", "classifying map", "associated bundle", nullhomotopic, PartitionOfUnity. Only #74043, #76293, #75137 and #76292 are near, as said above. #75214 is on another trace pairing (approximation property).
