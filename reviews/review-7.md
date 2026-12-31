# Review of 7 branches (smash products and multiplicative cohomology theories), 31 December 2026

Read-only review of the top commit of each branch: nothing was built and no tree was changed. Lean marked (not compiled) must be built first. Heads as assigned, base addc90d241. Main is 9a5cc9ccf8; between the two only `Homotopy/SphereWedge.lean` changed in the folders concerned.
Statements first, then proofs. **No false, vacuous or circular theorem was found.**
Not checked: the builds and logs; files of other people's pull requests (GitHub access ended during the review: open pull requests were searched by title and text only); page numbers in books.
"Jordan's library" = formal-math-library/quantum-topology, searched by keyword in the declaration list; only `GeneralizedCohomology/Multiplicative.lean` was opened.
Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.
All WAITING lines must be deleted before opening.

| Branch | Verdict | A |
|---|---|---|
| smash-product 6f263e1156 | ready after a text change | Q3 incomplete; statement on #76683 |
| smash-monoidal c61dc88dd8 | ready after a text change | credit for the reduced diagonal |
| smash-suspension 095afe5731 | not ready | a superfluous hypothesis; Q3 |
| multiplicative-theory f043edb290 | ready after a small code change | private duplicate of a Mathlib lemma |
| internal-products ac74975cba | ready after a text change | Q3 |
| cup-products 1d94f076da | not ready | a superfluous hypothesis; Q3 |
| smash-comparison 6cb6a6fd15 | ready after a text change; waits for thom-smash | which copy of SmashSpace.lean |

## WHAT WAS CHECKED ABOVE ALL
- **Signs.** With `a × b = (-1)^{pq} τ^*(b × a)` and `σ(a) × b = λ^*σ(a × b)`, the sign of `a × σ(b)` is `p(q+1) + pq ≡ p`: right. `interchange` has `(-1)^{qr}` for the middle factors `b`, `c`: right. The exchange of two suspension coordinates acts by `-1`: right, it has degree -1. `cup_comm` has `(-1)^{pq}`: right.
- **Is the structure satisfiable, too strong, too weak?** It is not too strong. If a theory has products with the other convention (`a × σ(b) = σ(a × b)`, `σ(a) × b = (-1)^q σ(a × b)`, as for `σ(a) = a × ι` with the interval coordinate last), then `a ×' b = (-1)^{pq} a × b` is again natural, associative, unital and graded commutative, and `σ(a) ×' b = σ(a ×' b)`. So the choice of the suspension isomorphisms in `ReducedCohomologyTheory` excludes no theory. It is not too weak: the right unit law, the second suspension law and interchange are proved from the fields. This was checked by hand; no example is formalized, and the text says so.
- **Associativity, unit, braiding**: `cross_assoc` pulls back along `α.hom : (X ∧ Y) ∧ Z → X ∧ (Y ∧ Z)`, `one_cross` along `λ.hom`, `cross_comm` along `β.hom : X ∧ Y → Y ∧ X`: all in the right direction. The unit is in `E⁰(S⁰)` with `𝟙_ = sphere 0`.
- **Topology.** `smash` is the quotient of `k(X × Y)`; quotient maps are multiplied only in `k(- × -)`, or with a locally compact factor. Where a homotopy uses the ordinary `I × (X ∧ Y)`, it goes through `k(I × (X ∧ Y))`, which is allowed since `X ∧ Y` is compactly generated and `I` locally compact.
- **Basepoints.** The basepoint of `X ∧ Y` is the class of the wedge, that of `S⁰` is the north pole and `e` the south pole; `X₊` is based at `inl`. Consistent.
- **Duplicates.** Mathlib: no smash product, no closed-subspace lemma for `UCompactlyGeneratedSpace`. Main: no smash product of two spaces, no monoidal structure on a homotopy category of spaces, no `X₊` as CW complex. Open pull requests with "smash": #76682, #76683 (ours), #76578, #59133 (spectra). No duplicate.
- **Roadmap quotes**: all exact.

## 1. smash-product: ready after a text change
A1. Q3 must have a counterexample for every hypothesis kept; `[UCompactlyGeneratedSpace A]` in `KelleyProd.continuous_mk` and `smash.continuous_mk` is not mentioned. In Q3, after "so with `X` a point the conclusion fails." insert:
   "The same space `A` shows that compact generation of the source is needed in `KelleyProd.continuous_mk` (the identity and the map to a point give `A → k(A)`) and in `smash.continuous_mk` (the identity and the constant map to the point of `S⁰` other than the basepoint give `A → A ∧ S⁰ = k(A)`)."
A2. "#76683 defines `SmashSpace`, the quotient of the ordinary product, for Thom spaces" is wrong: #76683 is "the collapse map onto a Thom space", and its branch `claude/thom-collapse` (8fb34df9ec) has no `SmashSpace`. The file is in `claude/thom-smash`, which is not open. Replace the sentence, up to "need not be a CW complex.", by: "The smash product as a quotient of the ordinary product, `SmashSpace`, is in preparation for Thom spaces (not yet a pull request); in that topology the product of two CW complexes need not be a CW complex." When thom-smash is opened, put its number here.
B1. Q2 leaves out other smash products on main. Replace "Main has a smash product of pointed types (`TauCeti.CategoryTheory.Category.Pointed.Smash.Basic`) and smash powers of one space, no smash product of two spaces." by "Main has smash products of pointed types (`TauCeti.CategoryTheory.Category.Pointed.Smash.Basic`) and of pointed simplicial sets (`TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic`), and smash powers of one space with the ordinary product topology (`TauCeti.Topology.Category.TopPair.FatWedge`), no smash product of two spaces."
B2. The smash product is itself a target of `AlgebraicTopology/README.md`, 4.8: "Use pointed objects in this category, products k(X×Y), compact-open mapping spaces followed by k, and the smash quotient." Add this sentence and file after the first quote; it answers the scope question better than the prerequisite argument.
C1. Three objects are called Kelley product: the type `KelleyProd`, the set `TauCeti.kelleyProd C D` on main and the based space `BasedTopologicalSpace.kelleyProd`. Add to the docstring of the last: "Its underlying set is all of `X × Y`; for the product of two subsets see `TauCeti.kelleyProd`."

Right: the Q3 counterexamples (the quotient is the Sierpiński space, which is a quotient of `[0,1]`), and `X ∧ S⁰` for `isPointedCW_smash`.

## 2. smash-monoidal: ready after a text change
A1. The credit to Jordan's library omits the reduced diagonal, which is there: `Canon/AlgebraicTopology/KTheory/Graded.lean`, `smashDiagonal (X : PointedTopCat) : X ⟶ smashProduct X X`. In Q2, before "I found no structure on the homotopy category of CW complexes there." insert: "The reduced diagonal of a pointed space is defined there in `library/Canon/AlgebraicTopology/KTheory/Graded.lean` (`smashDiagonal`)." The same line belongs in the summary, "Existing elsewhere".
B1. `smashMap`, `smashMap_homMk`, `smashSwapIso` and `sphereZeroSmashIso` are public and are the same as `⊗ₘ`, `homMk_tensorHom_homMk`, `β_` and `λ_`. Make them `private`, or say in each docstring that it is only the construction of the instance and that `⊗ₘ`, `β_`, `λ_` are to be used. (An instance body in a public section may not refer to a private definition if it is exposed; to be tried.)
C1. Q5 "all are under 30 lines. The two instances are longer": the `MonoidalCategory` instance has 35 lines, the `SymmetricCategory` instance 21. Replace by "all are under 30 lines, except the `MonoidalCategory` instance with 35, each of whose fields is a short proof."

Right: pentagon, both hexagons, the triangle, the two counterexamples in Q3 (`x ↦ x ∧ x` is injective).

## 3. smash-suspension: not ready
A1. **`suspensionSwap` does not need `[UCompactlyGeneratedSpace X.carrier]`**, and Q3 does not mention it. Multiplying the quotient map `X × I → ΣX` with `I` gives a map with the lifting property for every `X`, because `I` is locally compact (Mathlib: `Topology.IsQuotientMap.continuous_lift_prod_left`). Drop the instance argument in `suspensionSwap` and `suspensionSwap_mk`, and replace the continuity argument of `ofSuspension` (the block from `(continuous_of_kelleyProd` to `KelleyProd.continuous_fst)))`) by (not compiled):
   ```
   (ReducedSuspension.isQuotientMap_mk.continuous_lift_prod_left <| by
     refine Continuous.congr (f := fun p : (X.carrier × I) × I ↦
       (ReducedSuspension.mk (ReducedSuspension.mk (p.1.1, p.2), p.1.2) :
         (reducedSuspension.obj (reducedSuspension.obj X)).carrier)) (by fun_prop)
         fun p ↦ (suspMap_mk (slice X p.2) p.1.1 p.1.2).symm)
   ```
A2. **There is a counterexample for `suspLeft`**, so "declined" can go. Replace the Q3 line by:
   "- Q3 Hypotheses: changed — `suspensionSwap` holds for all based spaces. Compact generation of the suspended factor is kept in `smash.suspLeft`: let `X` be an infinite countably compact Hausdorff space whose compact subsets are finite (a suitable subspace of the Stone–Čech compactification of `ℕ`), with distinct points `xₙ`. By countable compactness every neighbourhood of `X × {0}` in `X × I` contains `X × [0, ε)` for some `ε > 0`, so `[xₙ, 1/n]` converges to the basepoint in `ΣX`, hence also in `ΣX ∧ S⁰ = k(ΣX)`. But `X ∧ S⁰ = k(X)` is discrete, and in its suspension, a wedge of circles, the points `[xₙ, 1/n]` do not converge to the basepoint. So `[x, t] ∧ e ↦ [x ∧ e, t]` is not continuous. The instance that `ΣX` is compactly generated needs it too: for `X` an uncountable set with a point `∞` whose neighbourhoods are the cocountable sets that contain it, all other points being isolated, one of them the basepoint `x₀`, compact subsets of `ΣX` meet only finitely many of the arcs `{[x, t]}`, so the points `[x, 1/2]` with `x ≠ ∞, x₀` form a set that is closed in `k(ΣX)` and not in `ΣX`."
   Existence of the first space: add to `ℕ` an accumulation point of every countable infinite subset, `ω₁` times; this gives a countably compact subspace of `βℕ` with `2^ℵ₀` points, while every infinite closed subset of `βℕ` has `2^(2^ℵ₀)`.
B1. `suspTensorIso` and `suspensionSwap` are not exposed and have no public formula on representatives (`Represents.…` is private), unlike the associator and the braiding in the previous branch. Outside the file nothing can be computed with them. Add next to `suspensionSwap` (not compiled):
   ```
   lemma suspTensorIso_hom_of {A B : BasedTopologicalSpace.{u}} {hA : isPointedCW A}
       {hB : isPointedCW B} [UCompactlyGeneratedSpace.{u} A.carrier] :
       (suspTensorIso (of A hA) (of B hB)).hom = homMk (smash.suspLeft A B) :=
     (rfl)

   lemma suspensionSwap_of {A : BasedTopologicalSpace.{u}} {hA : isPointedCW A} :
       suspensionSwap (of A hA) = homMk (BasedTopologicalSpace.suspensionSwap A) :=
     (rfl)
   ```
   and the same for `tensorSuspIso` with `smash.suspRight`.
B2. Naturality is stated only for `suspTensorIso`. Add `tensorSuspIso_hom_naturality`; it follows from the first and the naturality of the braiding.
C1. `suspensionSwap ≫ suspensionSwap = 𝟙` is missing; one line with `suspensionSwap_mk`.

Right: both formulas, the statement on the two orders (`[x, s] ∧ [y, t] ↦ [[x ∧ y, t], s]` on both sides).

## 4. multiplicative-theory: ready after a small code change
A1. The private lemma `units_smul_apply` is Mathlib's `AddMonoidHom.smul_apply` (`Algebra/GroupWithZero/Action/Hom.lean`), stated for every `DistribSMul`. The template counts private restatements as duplicates. Delete the lemma, and in the proof of `interchange` replace `units_smul_apply` by `AddMonoidHom.smul_apply` (not compiled). If the rewrite fails because the two actions of `ℤˣ` on `A →+ B` are not syntactically equal, keep the lemma and replace the Q1 line by "- Q1 Mathlib duplicates: checked — Mathlib has no multiplicative cohomology theories. The private lemma `units_smul_apply` differs from `AddMonoidHom.smul_apply` in the instance of the action of `ℤˣ`."
B1. "The structure is equivalent, and a construction of an example has less to prove." Equivalent to what is not said. Replace by "A structure with these three laws as further axioms would be equivalent; with the present one a construction of an example has less to prove."
B2. A reader will ask whether the sign convention excludes theories. Add to the module docstring, at the end of "Signs": "The convention is no restriction: products with `a × σ(b) = ρ^* σ(a × b)` and `σ(a) × b = (-1)^q λ^* σ(a × b)` become products as above after multiplying `a × b` by `(-1)^{pq}`."
C1. Q1 "Mathlib has no generalized cohomology theories": it has `TopPair.HomologyPretheory` (Eilenberg–Steenrod). Better: "Mathlib has no products on homology or cohomology theories."

Right: all signs (see above); the comparison with `MultiplicativeCohomologyTheory`, checked against the file: its axioms are internal and relative products, `mul_comm` with the Koszul sign and `δ(u · i^*v) = δ(u) · v`.

## 5. internal-products: ready after a text change
A1. Q3 begins with "checked" and then declines. **There is a counterexample.** Replace the line by:
   "- Q3 Hypotheses: checked — cocommutativity is kept in `cup_comm`: `C = S⁰ ∨ S² ∨ S² ∨ S⁴` is a comonoid with `Δ(x) = x ∧ e + e ∧ x` on the two spheres `S²` and `Δ(x) = x ∧ e + e ∧ x + j(x)` on `S⁴`, where `e` is the point of `S⁰` other than the basepoint and `j : S⁴ ≅ S² ∧ S² → C ∧ C` smashes the first `S²` with the second. In its integral cohomology the generators `a`, `b` of degree 2 satisfy `a ∪ b ≠ 0` and `b ∪ a = 0`."
   (Checked by hand: both sides of coassociativity on `S⁴` are the sum of the same six classes in `π₄(C ∧ C ∧ C)`; the counit laws hold since `j` goes to zero.)
B1. The roadmap asks for a graded-commutative coefficient ring, and the branch does not say that it is one. It follows from `cup_comm` with Mathlib's instance `IsCommComonObj (𝟙_ C)`. Either add the one-line lemma, or in the item `coefficientRing` write "the ring `E*(S⁰)`, graded commutative by `cup_comm`, since the unit is a cocommutative comonoid (Mathlib)".
C1. "All statements are for a comonoid `C` …": not for `Preserves`. Write "The products are defined for a comonoid `C` …".
C2. `pullRingHom` for an identity and a composite is missing ("naturally in X" in the roadmap). Optional: both follow from `pullRingHom_of`, `pull_id`, `pull_pull` and `DirectSum` extensionality.

Right: `unit_act`, `cup_act`, the ring and module laws, the coaction on `S⁰`.

## 6. cup-products: not ready
A1. **`[UCompactlyGeneratedSpace X]` in `addBasepointDiag` and `pull_addBasepointDiag_prodCross` follows from `hX`**: `X₊` is a pointed CW complex, hence compactly generated, and `X` is closed in it. By the template it must be derived. Add to the namespace `BasedTopologicalSpace` (not compiled):
   ```
   /-- If `X₊` is a pointed CW complex, then `X` is compactly generated. -/
   lemma uCompactlyGeneratedSpace_of_isPointedCW_addBasepoint
       (hX : isPointedCW (addBasepoint.obj X)) : UCompactlyGeneratedSpace.{u} X := by
     have : UCompactlyGeneratedSpace.{u} (PUnit.{u + 1} ⊕ X) := hX.uCompactlyGeneratedSpace
     have := (isClosed_range_inr (X := PUnit.{u + 1}) (Y := X)).uCompactlyGeneratedSpace
     have h := (IsEmbedding.inr (X := PUnit.{u + 1}) (Y := X)).toHomeomorph.symm.isQuotientMap
     exact uCompactlyGeneratedSpace_of_coinduced h.continuous h.eq_coinduced
   ```
   In `addBasepointDiag` drop the instance argument and write the continuity proof as
   ```
   have := uCompactlyGeneratedSpace_of_isPointedCW_addBasepoint hX
   KelleyProd.continuous_mk continuous_id continuous_id
   ```
   Then drop the argument in the `IsComonHom` instance, `addBasepointDiag_fst`, `addBasepointDiag_snd` and `pull_addBasepointDiag_prodCross`.
A2. After A1, in Q3 replace "- Q3 Hypotheses: checked — the Hausdorff hypothesis" by "- Q3 Hypotheses: changed — compact generation of `X` in `addBasepointDiag` is derived from the CW structure on `X₊`. The Hausdorff hypothesis".
B1. "`X₊` is a cocommutative comonoid" and "`X₊ → Y₊` is a map of comonoids for every continuous `X → Y`" need `X₊`, `Y₊` to be pointed CW complexes. Begin the third item with "for spaces `X`, `Y` such that `X₊` and `Y₊` are pointed CW complexes:".
C1. Main has `BasedTopologicalSpace.addBasepointInr` and `addBasepointInr_comp_addBasepoint_map`. `addBasepoint_map_inr` is the second on elements; say so in a docstring (it has none), or derive it.

Right: the CW structure (the added point is a 0-cell), `X₊ ∧ Y₊ ≅ k(X × Y)₊` (continuity on the open and closed part), `prodCross_eq_cup`, `a ∪ b = Δ^*(a × b)`; the counterexample for closed subspaces.

## 7. smash-comparison: ready after a text change; waits for smash-product and thom-smash
A1. **The copy of `SmashSpace.lean` is out of date.** It is equal to the one of the local branch `claude/thom-smash` (9be0fcd8c1, 30 December), but not to the later pushed `fork/claude/thom-smash` (cfe6054697, 31 December), whose docstring of `SmashSpace` has the further sentence "Both spaces are in one universe, because the quotient is formed for a pair of objects of `TopCat`." The Lean code is the same in both. Replace the copy by the file of cfe6054697, or drop it once thom-smash is on main; until then "copies the file … unchanged" is false for the pushed version.
C1. "for example if `X` and `Y` are compactly generated and one of them is locally compact": right, by `TauCeti.uCompactlyGeneratedSpace_prod_of_locallyCompactSpace_right` and `…_left` on main. Name them in the docstring.

Right: the bijection, naturality, the inverse, the Q3 counterexample (the point `∞ ∧ ∞` is not isolated in the quotient of `X × X`).

## SUMMARY FILE state-multiplicative.md
- "`Canon/AlgebraicTopology/KTheory/Graded.lean`: external products of graded K-theory": add the reduced diagonal `smashDiagonal`.
- "No theorem about it was found" (on `MultiplicativeCohomologyTheory`): the declaration list has declarations that use a structure of this name (`Canon/AlgebraicTopology/Bordism/Unoriented/GradedCupPow.lean`, `Chromatic/Landweber.lean`, `AlgebraicGeometry/Spectral/ZariskiSpectrum/Boundary.lean`). There are two structures with that name (`GeneralizedCohomology/Basic.lean` and `GeneralizedCohomology/Multiplicative.lean`). Write "No theorem about the structure of `Multiplicative.lean` was found; `Basic.lean` has another structure of the same name, which is used in several files."
