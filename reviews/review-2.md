# Review of 15 branches (third round: W*-algebras, characteristic classes), night of 30 December 2026

Read-only review: nothing built, no tree changed. Lean marked (not compiled) must be built first.
Statements and proofs were read. No false, vacuous or circular statement was found; signs and degrees agree with Milnor–Stasheff as I know the text (the book was not opened) and with the roadmap.
Merge: `git merge-tree` of all 15 with origin/main (9a5cc9ccf8) has no conflict. That does not show that they compile there; the base 454fb9bf9e is older.
Roadmap: verbatim quotes of group 1 (V4.Core, V4.PositivePredual) are exact. Group 2 cites the title of 3.3 without its "(C3.3)" and paraphrases correctly.
Not possible here: files of other pull requests (API refuses; titles and texts come from the search only). The files of Jordan's library named below are not in the local copy: their statements come from the declaration list, partly cut off.
"Jordan's library" = formal-math-library/quantum-topology, paths below `library/`.
Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.
All "WAITING:" lines must be deleted before opening (not repeated below).

Openable now, after the text fixes: ring-bockstein, complexification-metric, complexification-euler-class. All others wait (stacked pull requests are prohibited).

# Group 1: abstract W*-algebras
Jordan's library: no `WStarAlgebra`, no preduals, no Sakai; only von Neumann algebras on a Hilbert space and GNS. Nothing here is proved there.
Open pull requests: none with these statements besides our own.
Not circular: `IsPredual` is a property of a given subspace of the dual. `unique` compares two arbitrary ones by `mem_iff_upperScottContinuous`, whose right side does not mention P. `WStarAlgebra.predual` is chosen, then shown to be the only one.

## 1. predual-star: ready, but waits for #76631 and #74043
A. (stack) The branch carries 552502d733 "The Dixmier–Ng theorem, as in #74043" and f5d5c4c4c1 (#76631). Both must disappear by rebasing after they land. The same holds for branches 2–6.
No finding on the mathematics. The Q3 counterexamples checked by hand (ℂ² with (1,i); Banach limit; dense subspace of ℓ¹) are right.

## 2. wstar-jordan: ready, but waits for predual-star
No finding of severity A or B on the statements.

## 3. predual-mul: ready, but waits for predual-star, #76631, #76632, #74043
A. (stack) The branch contains the merge commit dbf73fb856. Open it from a fresh branch on main with its own commit only.
B. Normality of a representation is written out as `∀ ξ η, ∃ φ ∈ P, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ` here and again in Predual/Representation.lean and Predual/SeparableRepresentation.lean. A reviewer will probably ask for one named predicate, introduced in the first file that needs it (not compiled; adapt the binders to the file):
   `/-- A representation is normal with respect to P if its matrix coefficients belong to P. -/`
   `def Submodule.IsNormalRepresentation (P : Submodule ℂ (StrongDual ℂ A)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop := ∀ ξ η : H, ∃ φ ∈ P, ∀ a, φ a = ⟪ξ, π a η⟫_ℂ`
   If declined, say in Q2: "Main's `VonNeumannAlgebra.IsNormalFunctional` is for functionals on a von Neumann algebra on a Hilbert space and does not apply to an abstract algebra."

## 4. predual-unique: text fix; waits for predual-mul
A. Description, Q2 misstates #75137. Its text compares two normal functionals; the vector functional is a special case, and it too uses positive operators, not projections. Replace the sentence "#75137 (open) proves local domination … in place of projections." by:
   "#75137 (open) proves local domination for two normal functionals on a von Neumann algebra on a Hilbert space; the private `exists_forall_re_le` is the corresponding statement for positive functionals on an abstract W⋆-algebra, where no Hilbert space is given."
   (The description predual-jordan.md, Q2, line 18, has a similar sentence about "a vector functional on a corner"; not in my task, but worth the same look.)
B. Predual/Unique.lean:272, docstring of `mem_iff_upperScottContinuous` gives one direction of an iff. Replace by:
   "/-- **A positive functional belongs to a given predual if and only if it is normal.** The right side does not mention the predual. -/"

## 5. sakai: ready, but waits for predual-mul
Sakai's theorem is stated as it should be: an injective normal representation whose range is its own double commutant. The Hilbert space is in the universe of the algebra; harmless.
B. See 3 (named predicate for normality).
C. The roadmap sums over states, the code over all positive functionals of the predual; the description explains this.
Not on main (searched `WStarAlgebra`, `starAlgEquiv` with `VonNeumannAlgebra`).

## 6. separable-representation: ready, but waits for sakai
B. See 3. The route differs from the roadmap's and the description says so.

# Group 2: characteristic classes

## 7. ring-bockstein: can be opened now, after the text fix
A. Roadmap C1.2 fixes `TopCat.singularCohomologyBockstein` as the Bockstein, and says: "Build its coefficient-change compatibility with the graded and supported interfaces here; do not define a second Bockstein." The new `def TopCat.singularCohomologyRingBockstein` will be read as a second one. It is the pinned map composed with an isomorphism, so the code can stay; the text must say so.
   Description, replace the last two sentences of the first paragraph ("The existing … kernel of `f_*`.") by:
   "This is not a second Bockstein homomorphism. Section 1.2 (C1.2) of the same file fixes `TopCat.singularCohomologyBockstein` and asks for \"its coefficient-change compatibility\". That map starts from the cohomology of chains over `R` with values in `k`; mod 2 characteristic classes live in the cohomology of chains over `k`. The definition here is that map after the isomorphism of the two groups, which the file already used for the kernel of `f_*`."
   Docstring of the definition and module docstring, add: "It is `TopCat.singularCohomologyBockstein` of `0 → R → R → k → 0`, read on the cohomology of chains over `k`."
C. #75168 (open, functoriality of coefficient changes) works on the same file family; a rebase may be needed.
Jordan's library: `Sq¹` through lifts to ℤ/4 (SteenrodSquareTorsion.lean: `Sq¹ c = 0` gives a lift to ℤ/4), only for ℤ/2. No integral `β` with its kernel and image. Not a duplicate.

## 8. integral-stiefel-whitney: ready, but waits for ring-bockstein
Definition right: `W_{k+1} = β w_k`, `W_0 = 0`, `2 W = 0`, `W₁ = 0`, zero for `k > rank + 1`, and that bound is sharp.
Jordan's library: no integral Stiefel–Whitney classes found. No further finding.

## 9. ring-bockstein-cup: DO NOT OPEN before a decision; waits also for ring-bockstein
A. **For ℤ → ℤ/2 both main results are in substance proved in Jordan's library**, for relative singular cohomology mod 2:
   - `Canon/Lemmas/AlgebraicTopology/SteenrodSquareCartan.lean`, `steenrodSq_relativeCupProduct`: the Cartan formula; for k = 1 it says that `Sq¹` is a derivation;
   - `…/SteenrodSquare.lean`, `steenrodSq_self`: `Sqⁿ` of a class of degree n is its cup square; for n = 1 this is our degree-one theorem;
   - `…/SteenrodSquareBockstein.lean`, `exists_steenrodSq_one_eq`: `Sq¹` is computed by lifts to ℤ/4, that is, it is the Bockstein.
   Not there: general `f : R → k`, the signs `(-1)ᵖ`, the integral lift `β`, and the comparison with Tau Ceti's own cohomology. Whether this counts as "proved there" is to be decided.
   If it is opened, add to Q2: "Outside Tau Ceti, the library `formal-math-library/quantum-topology` proves the Cartan formula for Steenrod squares on relative singular cohomology mod 2, that `Sqⁿ` is the cup square in degree `n`, and that `Sq¹` is computed by lifts to `ℤ/4`. Together these contain the case `ℤ → ℤ/2`. New here are general coefficient rings, with signs, and the integral Bockstein homomorphism."
B. Q2 does not name main's `Cohomology/Cup/SquareModTwo.lean`, which makes the same computation for lifts to ℤ/4 inside a proof. Add: "`TopCat.singularCup_self_eq_zero_iff_of_two_smul_eq_zero` on main uses the analogous computation for lifts to `ℤ/4` inside its proof; its statement is that the cup square is injective when `H₁` is killed by `2`."
B. BocksteinCup.lean, `local macro "cochains("` and `local macro "val("`: CLAUDE.md prefers definitions to custom term syntax. Main has a precedent (`evenH(` in Projectivization/Chern/*). Replace them by private reducible definitions, or say in the docstring why not. (`evenH(` in Pontryagin/Basic.lean copies the precedent; no change.)
C. Imports `RestrictScalars.Unit` and `Cohomology.Bockstein`: check whether they are still needed beside `BaseChange.Bockstein`. Remove the extra blank lines (221, 222, 292).

## 10. integral-stiefel-whitney-reduction: waits for 8 and 9, and for the decision on 9
Formula right: `w₁ w_j + (j+1) w_{j+1}`, equal to the roadmap's `(j−1)` mod 2; `W₃ ↦ w₃ + w₁ w₂`.
Jordan's library has only definitions here (`SatisfiesWuFormula`, `wuClass`); no such formula for `w_j` proved. No open pull request with it.
If 9 is not opened, this one needs its two results in some other way.

## 11. complexification-metric: can be opened now, after the text fix
A. Q2 says that main's Riemannian file does not give fibre inner products or topological statements. That file (`Geometry/Manifold/VectorBundle/Riemannian/Complexification.lean`) does have the fibre inner product `complexificationInnerProductSpace` of a smooth metric, its values on pure tensors, and continuity of the fibre norm. Replace "and `Geometry/Manifold/…` a smooth metric on the complexification of a smooth bundle. Neither gives fibre inner products for Mathlib's norm on `ℂ ⊗[ℝ] E x` or statements for topological bundles." by:
   "and `Geometry/Manifold/VectorBundle/Riemannian/Complexification.lean` the same Hermitian form for a smooth metric `g` on a smooth bundle, with its values on pure tensors and the continuity of its fibre norm. That inner product is built from `g`, not from an inner product on the fibres `E x`, and needs a smooth structure; `TauCeti.chernClass` takes fibre inner products on a topological bundle."
B. A reviewer will ask why the formula on pure tensors is proved twice. Either deduce main's version from the new linear-algebra file, or answer: "The smooth version can be deduced from this one in a separate refactoring."

## 12. pontryagin-classes: text fix; waits for complexification-metric
Definition right: `pᵢ = (−1)ⁱ c₂ᵢ(ℂ ⊗ E)`; the correction term of the sum formula is in the right degrees.
A. Q2, last sentence: "without theorems about them, and studies `p₁`" understates Jordan's library. Replace the sentence by:
   "Outside Tau Ceti, the library `formal-math-library/quantum-topology` defines Pontryagin classes from an abstract system of Chern classes, without theorems about them. For `p₁` it proves existence and uniqueness over a compact base, and invariance under bundle maps over homeomorphisms (`IsFirstPontryaginClass`). The higher classes, the sum formula, stability and vanishing were not found there."
B. The text says that #73883 "defines … as `-c₂` of its complexification". Its description does not say this as a definition and its files could not be read. Replace "defines the first Pontryagin class … and proves `p₁ = c₁² - 2c₂`" by "computes the first Pontryagin class of the real bundle underlying a complex bundle, `p₁ = c₁² - 2c₂`, through `ℂ ⊗ E ≅ E ⊕ Ē`", unless someone has read its files.
B. If #73883 lands first there will be two definitions of `p₁` in neighbouring folders (`Chern/Pontryagin/`, `Pontryagin/`). Then make one the case `i = 1` of the other in this pull request; a sentence for later will not satisfy the reviewer.

## 13. pontryagin-mod-two: ready, but waits for pontryagin-classes
`cⱼ(ℂ ⊗ E) ≡ wⱼ²` and `pᵢ ≡ w₂ᵢ²` right. Jordan's library: not found.
C. Q3 admits that no counterexample is known without Hausdorff; by the template such a line begins with `declined`. Replace "Q3 Hypotheses: checked —" by "Q3 Hypotheses: declined —".

## 14. complexification-euler-class: can be opened now, after the text fix
Sign right: `(−1)^{n(n−1)/2}`, as for the orientation of `ℂ ⊗ W ≅ W ⊕ W`.
A. Q2, add: "Outside Tau Ceti, the library `formal-math-library/quantum-topology` proves the case of a complex line bundle `V` over a compact base in terms of Chern classes, `c₂(ℂ ⊗ V) = -c₁(V)²` (`eq_neg_cup_of_isChernClass_complexified`). General rank and the orientation statement were not found there."
B. Placement: main has `Topology/VectorBundle/Orientation/Complex/Complexification.lean` with the 2-torsion theorem on the same class. Put the new theorem there if the imports allow it, or say why it has its own file.

## 15. pontryagin-euler-class: text fix; waits for 12 and 14
`pᵣ = e²` with sign 1, right.
A. Q2, add: "Outside Tau Ceti, the library `formal-math-library/quantum-topology` has the case `r = 1` for the plane bundle underlying a complex line bundle over a compact base, as `c₂(ℂ ⊗ V) = -c₁(V)²` (`eq_neg_cup_of_isChernClass_complexified`)."
C. #73384 (open) also compares the top Chern class with the Euler class; the proof uses the version already on main.
